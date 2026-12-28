// Finds the TLA+ models of a repository. A model is a .cfg file with modules in
// the same folder.
import { readText, Unreadable, type Repo } from "./github.ts";
import { configsOf, moduleFor, modulesOf, type TlaFile } from "./tla-files.ts";

const folderOf = (path: string) => path.slice(0, path.lastIndexOf("/") + 1);

/** The names in the folder of a file. A link says itself that it cannot be read. */
function beside(repo: Repo, path: string) {
  const folder = folderOf(path);
  return [...repo.files.keys(), ...repo.links]
    .filter((other) => folderOf(other) === folder)
    .map((other) => other.slice(folder.length));
}

/** The .cfg files that have a module beside them. */
export function tlaModels(repo: Repo) {
  const paths = [...repo.files.keys()];
  const folders = new Set(
    paths.filter((path) => path.endsWith(".tla")).map(folderOf),
  );
  return configsOf(paths).filter((path) => folders.has(folderOf(path)));
}

/**
 * The files to start with for a .tla or .cfg file, the file itself first, or
 * nothing if it does not say what to import.
 */
export function partsOf(repo: Repo, path: string): string[] {
  const folder = folderOf(path),
    name = path.slice(folder.length),
    names = beside(repo, path);
  const modules = modulesOf(names);
  let others: string[];
  if (name.endsWith(".cfg")) {
    const module = moduleFor(name, modules);
    // The name says nothing, so the reader chooses from all modules.
    others = (module === undefined ? modules : [module]).map((m) => m + ".tla");
  } else if (name.endsWith(".tla")) {
    const module = name.slice(0, -4);
    others = configsOf(names).filter((c) => moduleFor(c, modules) === module);
  } else return [];
  return others.length ? [path, ...others.map((other) => folder + other)] : [];
}

/** Reads files of one folder. One that cannot be read says why. */
export const readParts = (repo: Repo, paths: string[]): Promise<TlaFile[]> =>
  Promise.all(
    paths.map(async (path) => {
      const file = path.slice(folderOf(path).length);
      try {
        return { file, text: await readText(repo, path) };
      } catch (error) {
        const why = error instanceof Error ? error.message : String(error);
        return { file, error: why };
      }
    }),
  );

const inFolder = (repo: Repo, from: string, modules: string[]) => {
  const names = new Set(beside(repo, from));
  return modules
    .map((m) => m + ".tla")
    .filter((m) => repo.partial || names.has(m));
};
/** Whether the folder of a file has, or may have, one of the modules. */
export const hasModules = (repo: Repo, from: string, modules: string[]) =>
  inFolder(repo, from, modules).length > 0;
/** Reads those of the modules that are in the folder of a file. */
export const readModules = (repo: Repo, from: string, modules: string[]) =>
  readParts(
    repo,
    inFolder(repo, from, modules).map((name) => folderOf(from) + name),
  );

/** Each file is a question to the site, which allows only so many. */
const most = 40;

/** Whether a file that the list lacks is there after all. */
async function isThere(repo: Repo, path: string) {
  try {
    await readText(repo, path);
    return true;
  } catch (error) {
    // A lost connection says nothing. Reading it again tells the reader.
    return !(error instanceof Unreadable);
  }
}

/**
 * Reads what to start with for a .tla or .cfg file, or nothing if it does not
 * say what to import. A shortened list may lack the file with the same name,
 * so Studio asks for that one. What it finds else is then not `sure`.
 */
export async function readModel(
  repo: Repo,
  path: string,
): Promise<{ files: TlaFile[]; sure: boolean }> {
  let paths = partsOf(repo, path);
  const isConfig = path.endsWith(".cfg");
  const twin = path.slice(0, -4) + (isConfig ? ".tla" : ".cfg");
  const known = repo.files.has(twin) || repo.links.has(twin);
  const ask = repo.partial && !known;
  const there = ask && (await isThere(repo, twin));
  // A module can have several .cfg files, but a .cfg has one module.
  if (there) paths = [path, twin, ...(isConfig ? [] : paths.slice(1))];
  if (paths.length > most) {
    // The list shows the .cfg files, and the reader takes one.
    if (!isConfig) return { files: [], sure: false };
    throw Error(
      "its name fits none of the " +
        (paths.length - 1) +
        " modules in its folder, which are too many to read. Download the right one and open both files",
    );
  }
  return {
    files: await readParts(repo, paths),
    sure: !ask || there,
  };
}
