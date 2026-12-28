import type { Origin } from "./github.ts";
import { elementOf } from "./guards.ts";
import { showLines } from "./source-view.ts";
import {
  choose,
  configFor,
  configsOf,
  moduleFor,
  modulesOf,
  readAnswer,
  type Answer,
  type Choice,
  type ImportRequest,
  type Note,
  type TlaFile,
} from "./tla-files.ts";
import { hasModules, readModules } from "./tla-repo.ts";
import type * as T from "./types.ts";

/** The dialog that turns .tla and .cfg files into a Qedo model. */
export function installTla({
  $,
  modal,
  dialog,
  toast,
  createWorker,
  addFiles,
  load,
}: Pick<T.UI, "$" | "modal" | "dialog" | "toast"> & {
  createWorker: () => Worker;
  addFiles: () => void;
  load: (name: string, source: string, origin?: Origin) => void;
}) {
  let content: HTMLElement | undefined;
  let files = new Map<string, string>();
  /** Why some of the files, which have an empty text, cannot be read. */
  let unreadable = new Map<string, string>();
  let shown: Choice = {};
  let picked: Choice = {};
  /** What else there is to say about the files that came last. */
  let remark = "";
  /** The file of a repository that the import began with. */
  let origin: Origin | undefined;
  /** Whether the reader added files of their own to it. */
  let mixed = false;
  /** Whether the reader went to choose more files, so the dialog must stay. */
  let adding = false;
  let ready: (() => void) | undefined;
  let worker: Worker | undefined;
  let timeout: number | undefined;
  /** Counts what was started, so that a late answer is known. */
  let turn = 0;

  // Studio has one dialog, so another feature may show something else in it.
  const isOpen = () => dialog.open && content?.isConnected === true;

  function stop() {
    turn++;
    clearTimeout(timeout);
    worker?.terminate();
    worker = undefined;
    ready = undefined;
  }
  dialog.addEventListener("close", () => {
    if (!isOpen()) stop();
  });

  /**
   * Opens the dialog with these files, or adds them if it is open. The remark
   * is for a model that opens at once, whose message replaces others.
   */
  async function open(
    added: TlaFile[],
    about = "",
    from?: { origin: Origin; sure: boolean },
  ) {
    if (dialog.open && !isOpen()) {
      // Whatever is in there ends its work when the event arrives.
      const closed = new Promise((resolve) => {
        dialog.addEventListener("close", resolve, { once: true });
      });
      dialog.close();
      await closed;
    }
    if (!isOpen()) {
      show();
      origin = from?.origin;
    }
    mixed = !from;
    take(added);
    remark = about;
    adding = false;
    update(from?.sure === false ? false : undefined);
  }

  function take(added: TlaFile[]) {
    for (const file of added) {
      unreadable.delete(file.file);
      files.set(file.file, "text" in file ? file.text : "");
      if ("error" in file) unreadable.set(file.file, file.error);
    }
  }

  function show() {
    files = new Map();
    unreadable = new Map();
    shown = {};
    picked = {};
    modal(
      "Import a TLA+ model",
      '<div id="tla"><div class="fields"><label>Module<select id="tlaModule"></select></label>' +
        '<label>Settings (.cfg)<select id="tlaConfig"></select></label></div>' +
        '<button type="button" class="border" id="tlaAdd">Add files…</button>' +
        '<p id="tlaStatus" role="status"></p><div id="tlaNotes"></div>' +
        '<pre id="tlaSource" class="sourceLines" tabindex="0" aria-label="Source" hidden></pre>' +
        '<button class="primary" id="tlaOpen" disabled>Open model</button></div>',
      () => ready?.(),
    );
    content = $("tla");
    $("tlaAdd").onclick = add;
    // Else the focus is on the button that closes the dialog.
    $("tlaAdd").focus();
    const module = elementOf($("tlaModule"), HTMLSelectElement),
      config = elementOf($("tlaConfig"), HTMLSelectElement);
    module.onchange = () => {
      picked.module = module.value;
      // The .cfg follows if it was not chosen and another one fits.
      shown.config =
        configFor(module.value, files.keys(), shown.config) ?? shown.config;
      update();
    };
    config.onchange = () => {
      picked.config = config.value;
      // The module follows if its name fits.
      if (moduleFor(config.value, modulesOf(files.keys())))
        delete picked.module;
      update();
    };
  }

  function add() {
    adding = true;
    addFiles();
  }

  /** Imports what is chosen. `known` says whether that was certain before. */
  function update(known?: boolean) {
    stop();
    const choice = choose(files, picked, shown);
    const { module, config } = choice;
    // The modules that Studio reads by itself leave no more to choose.
    const certain = known ?? choice.certain;
    shown = { module, config };
    fill($("tlaModule"), modulesOf(files.keys()), module);
    fill($("tlaConfig"), configsOf(files.keys()), config);
    if (!module || !config) {
      report(
        module
          ? "Add the .cfg file. It says what the constants are and what to check."
          : "Add the .tla file of the model.",
      );
      return;
    }
    const lost = [module + ".tla", config].filter((f) => unreadable.has(f));
    if (lost.length) {
      report("Studio cannot read " + lost.join(" and ") + ".", [], true);
      return;
    }
    report("Importing…");
    const active = (worker = createWorker());
    const settle = (answer?: Answer, failure = "") => {
      if (worker !== active) return;
      stop();
      if (!isOpen()) return;
      if (!answer) report(failure, [], true);
      else if ("error" in answer) {
        if (!fetchMissing(answer.missing, certain)) refuse(answer);
      } else {
        const finish = (more = "") => {
          dialog.close();
          load(module, answer.qedo, mixed ? undefined : origin);
          toast(more + "Imported " + module + ".tla with " + config + ".");
        };
        ready = finish;
        if (certain && !adding && !answer.notes.length && !unreadable.size)
          finish(remark && remark + " ");
        else offer(answer.notes);
      }
    };
    active.onerror = () => {
      settle(undefined, "The import stopped unexpectedly.");
    };
    active.onmessage = ({ data }: MessageEvent<{ tla: string }>) => {
      let answer: Answer;
      try {
        answer = readAnswer(data.tla);
      } catch {
        settle(undefined, "The import gave an answer that Studio cannot read.");
        return;
      }
      settle(answer);
    };
    timeout = window.setTimeout(() => {
      settle(undefined, "The import took longer than 15 seconds.");
    }, 15000);
    const readable = [...files.keys()].filter((name) => !unreadable.has(name));
    const request: ImportRequest = {
      root: module,
      config,
      names: readable,
      texts: readable.map((name) => files.get(name) ?? ""),
    };
    active.postMessage({ tla: request });
  }

  /** Reads modules that are missing from the repository, if it has them. */
  function fetchMissing(missing: string[], certain: boolean) {
    const wanted = missing.filter((m) => !files.has(m + ".tla"));
    const mine = turn;
    if (!origin || !hasModules(origin.repo, origin.path, wanted)) return false;
    report("Reading the modules that it uses…");
    void readModules(origin.repo, origin.path, wanted).then((found) => {
      if (turn !== mine || !isOpen()) return;
      take(found);
      update(certain);
    });
    return true;
  }

  function offer(notes: Note[]) {
    report(
      notes.length
        ? "The model is ready. Read " +
            (notes.length === 1 ? "this note" : "these notes") +
            " first."
        : "The model is ready.",
      notes,
    );
    const button = elementOf($("tlaOpen"), HTMLButtonElement);
    button.disabled = false;
    // Someone who goes through a list with the keys stays there.
    if (!(document.activeElement instanceof HTMLSelectElement)) button.focus();
  }

  function refuse({ error, missing }: Extract<Answer, { error: Note }>) {
    report(
      missing.length
        ? "Add " + missing.map((m) => m + ".tla").join(", ") + "."
        : "Studio cannot import this model.",
      [error],
      !missing.length,
    );
  }

  /** Says how it went. The place of the first note is shown. */
  function report(text: string, notes: Note[] = [], bad = false) {
    // The focus would be lost with what goes away here.
    const focused = document.activeElement;
    const homeless = ["tlaOpen", "tlaNotes", "tlaSource"].some((id) =>
      $(id).contains(focused),
    );
    elementOf($("tlaOpen"), HTMLButtonElement).disabled = true;
    $("tlaStatus").textContent = text;
    $("tlaStatus").classList.toggle("bad", bad);
    const failures = [...unreadable].map(([file, error]) => {
      const row = document.createElement("p");
      row.className = "bad";
      row.textContent = file + ": " + error;
      return row;
    });
    const rows = notes.map(noteRow);
    $("tlaNotes").replaceChildren(...failures, ...rows);
    $("tlaSource").hidden = true;
    if (homeless) $("tlaAdd").focus();
    rows.find((row) => !row.disabled)?.click();
  }

  function noteRow(note: Note) {
    const row = document.createElement("button");
    row.type = "button";
    row.className = note.severity === "warning" ? "warn" : "bad";
    const text = files.get(note.file);
    // A problem with a whole file has no place in it.
    const placed = text !== undefined && note.to > 0;
    const place = document.createElement("b");
    place.textContent = note.file + (placed ? ", line " + note.line : "");
    row.append(place, note.message);
    if (note.help) {
      const help = document.createElement("small");
      help.textContent = note.help;
      row.append(help);
    }
    row.disabled = !placed;
    row.onclick = () => {
      if (text === undefined) return;
      for (const other of $("tlaNotes").querySelectorAll("button"))
        other.ariaPressed = String(other === row);
      const view = $("tlaSource");
      view.hidden = false;
      showLines(view, text, note.line, note.from, note.to);
    };
    return row;
  }

  return { open, isOpen, add };
}

function fill(
  select: HTMLElement,
  names: string[],
  chosen: string | undefined,
) {
  const control = elementOf(select, HTMLSelectElement);
  control.replaceChildren(
    ...names.map((n) => new Option(n, n, false, n === chosen)),
  );
  control.disabled = !names.length;
}
