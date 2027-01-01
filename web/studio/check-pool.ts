import { required } from "./guards.ts";
import type { CheckResult, Model } from "./types.ts";
import type { Files, Projection } from "./worker.ts";

type Input = { source: string; files: Files; skipProof?: boolean };
export type SweepRequest = Input & { slot: number; limit: number };
type Reply =
  | { proving: true }
  | CheckResult
  | Projection
  | { width: number; estimates: string[] };

// One pool per validation. Keep the owner of each graph so projection
// requests use its local index, even after changing the selected size.
export class CheckPool {
  private proofTimer?: number;
  private workers: Worker[] = [];
  private owners = new WeakMap<Model, Worker>();
  width = 1;
  preview?: (estimates: string[]) => void;

  private readonly create: () => Worker;
  private readonly receive: (reply: CheckResult | Projection) => void;
  private readonly failed: () => void;
  constructor(
    create: () => Worker,
    receive: (reply: CheckResult | Projection) => void,
    failed: () => void,
  ) {
    this.create = create;
    this.receive = receive;
    this.failed = failed;
  }

  owner(model: Model) {
    return required(this.owners.get(model), "graph worker");
  }

  terminate() {
    clearTimeout(this.proofTimer);
    for (const worker of this.workers) worker.terminate();
    this.workers = [];
  }

  run(input: Input, limit = Math.min(4, navigator.hardwareConcurrency || 1)) {
    this.width = 1;
    const models: Model[] = [];
    let estimates: string[] = [];
    let remaining = 1;
    const fail = () => {
      this.terminate();
      // A browser can refuse additional workers. Discard all partial
      // results and retry once within the original validation deadline.
      if (limit > 1 && remaining > 0) this.run(input, 1);
      else this.failed();
    };
    const start = (slot: number) => {
      try {
        const worker = this.create();
        this.workers.push(worker);
        worker.onerror = (event) => {
          if (this.workers[slot] !== worker) return;
          event.preventDefault();
          fail();
        };
        worker.onmessage = ({ data }: MessageEvent<Reply>) => {
          if (this.workers[slot] !== worker) return;
          // A synchronous solver call can outlast its own timeout. Restart
          // without the optional proof, within the same validation deadline.
          if ("proving" in data) {
            this.proofTimer = window.setTimeout(() => {
              this.terminate();
              this.run({ ...input, skipProof: true }, limit);
            }, 3000);
            return;
          }
          clearTimeout(this.proofTimer);
          if ("query" in data) {
            this.receive(data);
            return;
          }
          if ("width" in data) {
            estimates = data.estimates;
            this.preview?.(estimates);
            remaining = this.width = data.width;
            for (let i = 1; i < data.width && this.workers[0] === worker; i++)
              start(i);
            return;
          }
          if (data.errors?.length || data.solver) {
            this.terminate();
            this.receive(data);
            return;
          }
          data.models.forEach((model, i) => {
            const index = i * this.width + slot;
            const count = estimates[index];
            if (count) model.assignments = count;
            models[index] = model;
            this.owners.set(model, worker);
          });
          if (--remaining === 0) this.receive({ models });
        };
        worker.postMessage({
          ...input,
          slot,
          limit: slot === 0 ? limit : this.width,
        } satisfies SweepRequest);
      } catch {
        fail();
      }
    };
    start(0);
  }
}
