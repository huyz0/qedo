// Which of the chosen files make a TLA+ model, and what the importer says.
import * as v from "valibot";

/** A .tla or .cfg file that was chosen, or why it cannot be read. */
export type TlaFile = { file: string } & ({ text: string } | { error: string });

/** Whether this names a .tla or .cfg file. */
export const isTla = (path: string) => /\.(tla|cfg)$/.test(path);

/** Module names, or names of .cfg files with their ending. */
export const modulesOf = (files: Iterable<string>) =>
  [...files].filter((f) => f.endsWith(".tla")).map((f) => f.slice(0, -4));
export const configsOf = (files: Iterable<string>) =>
  [...files].filter((f) => f.endsWith(".cfg"));

/** The module that a .cfg file is for, by its name: `MC.cfg` or `MCsmall.cfg` for `MC`. */
export function moduleFor(config: string, modules: string[]) {
  const name = config.slice(0, -4);
  return modules
    .filter((m) => name.startsWith(m))
    .sort((a, b) => b.length - a.length)[0];
}

/** The .cfg file that is for a module, by its name. The one that is shown comes first. */
export function configFor(
  module: string,
  files: Iterable<string>,
  shown?: string,
) {
  const all = [...files];
  const modules = modulesOf(all),
    configs = configsOf(all);
  return [shown, module + ".cfg", ...configs].find(
    (c) =>
      c !== undefined &&
      configs.includes(c) &&
      moduleFor(c, modules) === module,
  );
}

/** The first module that no other one uses. */
function topModule(files: Map<string, string>) {
  const used = new Set<string>();
  for (const [file, text] of files) {
    if (!file.endsWith(".tla")) continue;
    for (const [, names = ""] of text.matchAll(
      /\b(?:EXTENDS|INSTANCE)\s+(\w+(?:\s*,\s*\w+)*)/g,
    ))
      for (const name of names.split(/\s*,\s*/))
        if (name + ".tla" !== file) used.add(name);
  }
  const modules = modulesOf(files.keys());
  return modules.find((m) => !used.has(m)) ?? modules[0];
}

export interface Choice {
  module?: string | undefined;
  config?: string | undefined;
}

/**
 * What to import. `picked` is what the reader chose in the lists. The rest
 * follows from the names, but what is `shown` stays: new files may only correct
 * old ones. Both name files that are in `files`.
 */
export function choose(
  files: Map<string, string>,
  picked: Choice = {},
  shown: Choice = {},
): Choice & { certain: boolean } {
  const modules = modulesOf(files.keys()),
    configs = configsOf(files.keys());
  const named = (config: string) => modules.includes(config.slice(0, -4));
  const config =
    picked.config ??
    shown.config ??
    (picked.module && configFor(picked.module, files.keys())) ??
    configs.find(named) ??
    configs[0];
  const module =
    picked.module ??
    (config === undefined ? undefined : moduleFor(config, modules)) ??
    (shown.config === undefined ? undefined : shown.module) ??
    topModule(files);
  return {
    module,
    config,
    certain:
      picked.module === undefined &&
      config !== undefined &&
      configs.length === 1 &&
      (modules.length === 1 || named(config)),
  };
}

const noteSchema = v.object({
  file: v.string(),
  from: v.number(),
  to: v.number(),
  line: v.number(),
  column: v.number(),
  severity: v.string(),
  message: v.string(),
  help: v.nullish(v.string()),
});
export type Note = v.InferOutput<typeof noteSchema>;
const answerSchema = v.union([
  v.object({ qedo: v.string(), notes: v.array(noteSchema) }),
  v.object({ error: noteSchema, missing: v.array(v.string()) }),
]);
export type Answer = v.InferOutput<typeof answerSchema>;

/** Reads what `import_tla` returned, and throws if it is something else. */
export const readAnswer = (json: string) =>
  v.parse(answerSchema, JSON.parse(json));

/** What the worker needs to import a model. */
export interface ImportRequest {
  root: string;
  config: string;
  names: string[];
  texts: string[];
}
