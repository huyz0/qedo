import init from "z3-solver/build/z3-built.js";
import bytes from "z3-solver/build/z3-built.wasm?gzip";
import { readCheck } from "./checker-data.ts";
import type { Explorer } from "./pkg/qedo_wasm_viz.js";

// Run the synchronous C API inside the existing worker. No solver threads
// or remote service. The page can terminate the worker at its deadline.
export async function solve(session: Explorer) {
  const stream = new Blob([bytes])
    .stream()
    .pipeThrough(new DecompressionStream("gzip"));
  const z3 = await init({
    wasmBinary: await new Response(stream).arrayBuffer(),
  });
  const doc = session.solve((script: string) => {
    const input = new TextEncoder().encode(script + "\0");
    const config = z3._Z3_mk_config();
    const context = z3._Z3_mk_context(config);
    z3._Z3_del_config(config);
    // An unsatisfiable query may still ask for model values.
    z3._set_noop_error_handler(context);
    const pointer = z3._malloc(input.length);
    try {
      z3.HEAPU8.set(input, pointer);
      return z3.UTF8ToString(z3._Z3_eval_smtlib2_string(context, pointer));
    } finally {
      z3._free(pointer);
      z3._Z3_del_context(context);
    }
  });
  return doc === undefined ? undefined : readCheck(doc);
}
