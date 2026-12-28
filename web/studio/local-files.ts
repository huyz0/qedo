import { tla } from "./site.ts";
import type { TlaFile } from "./tla-files.ts";
// File handles are scoped to this page. Never persist paths, permissions or sources.
interface PickerOptions {
  types: { description: string; accept: Record<string, string[]> }[];
  multiple?: boolean;
  suggestedName?: string;
}
declare global {
  interface Window {
    showOpenFilePicker?: (
      options: PickerOptions,
    ) => Promise<FileSystemFileHandle[]>;
    showSaveFilePicker?: (
      options: PickerOptions,
    ) => Promise<FileSystemFileHandle>;
  }
  interface DataTransferItem {
    getAsFileSystemHandle?: () => Promise<FileSystemHandle | null>;
  }
  interface FileSystemFileHandle {
    requestPermission?: (options: {
      mode: "readwrite";
    }) => Promise<PermissionState>;
  }
}

const types = [
  { description: "Qedo specification", accept: { "text/plain": [".qed"] } },
];
/** What Studio opens, besides what it writes. */
const readable = tla
  ? [
      {
        description: "Qedo and TLA+",
        accept: { "text/plain": [".qed", ".tla", ".cfg"] },
      },
    ]
  : types;
/** The endings of the files that Studio opens. */
export const endings = readable.flatMap((t) => t.accept["text/plain"]);
export interface LocalFile {
  handle?: FileSystemFileHandle;
  raw: string;
}
export interface Opened {
  name: string;
  source: string;
  local: LocalFile;
}

async function read(file: File) {
  const raw = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
    await file.arrayBuffer(),
  );
  if (raw.includes("\0")) throw Error("Expected a UTF-8 text file.");
  return raw;
}
const normal = (raw: string) =>
  raw.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");

const lowerEnding = (name: string) =>
  name.replace(/\.\w+$/, (ending) => ending.toLowerCase());

async function readTla(file: File): Promise<TlaFile> {
  const name = lowerEnding(file.name);
  try {
    return { file: name, text: normal(await read(file)) };
  } catch (error) {
    return error instanceof DOMException
      ? unreachable(name)
      : { file: name, error: "this is not a UTF-8 text file" };
  }
}
const isTla = (name: string) => tla && /\.(tla|cfg)$/i.test(name);
/** A file that was moved, or that the reader may not open. */
const unreachable = (file: string): TlaFile => ({
  file,
  error: "the browser cannot read this file. Choose it again",
});

export async function openLocal(
  file: File,
  handle?: FileSystemFileHandle,
): Promise<Opened | TlaFile> {
  if (isTla(file.name)) return readTla(file);
  if (!/\.qed$/i.test(file.name)) throw Error("Choose a .qed file.");
  const raw = await read(file);
  return {
    name: file.name.replace(/\.qed$/i, "") || "untitled",
    source: normal(raw),
    local: handle ? { handle, raw } : { raw },
  };
}

export async function pickFiles() {
  if (!window.showOpenFilePicker) return null;
  const handles = await window.showOpenFilePicker({
    types: readable,
    multiple: true,
  });
  return handles.map(async (handle) => {
    let file: File;
    try {
      file = await handle.getFile();
    } catch (error) {
      if (isTla(handle.name)) return unreachable(lowerEnding(handle.name));
      throw error;
    }
    return openLocal(file, handle);
  });
}

export function droppedFiles(data: DataTransfer) {
  // Capture every item synchronously, before the browser clears the drag store.
  const items = Array.from(data.items).filter((item) => item.kind === "file");
  if (!items.length) return Array.from(data.files, (file) => openLocal(file));
  return items.map(async (item) => {
    const file = item.getAsFile();
    if (!file) throw Error("Drop .qed files, not folders.");
    const handle = await item.getAsFileSystemHandle?.().catch(() => null);
    if (handle?.kind === "directory")
      throw Error("Choose individual .qed files.");
    return openLocal(
      file,
      typeof FileSystemFileHandle !== "undefined" &&
        handle instanceof FileSystemFileHandle
        ? handle
        : undefined,
    );
  });
}

export function encodeSource(source: string, local?: LocalFile) {
  const original = local?.raw ?? "";
  const eol = original.match(/\r\n?|\n/)?.[0] ?? "\n";
  return (
    (original.startsWith("\uFEFF") ? "\uFEFF" : "") +
    source.replaceAll("\n", eol)
  );
}

export async function pickDestination(name: string) {
  if (!window.showSaveFilePicker) return null;
  const handle = await window.showSaveFilePicker({
    types,
    suggestedName: name + ".qed",
  });
  if (!/\.qed$/i.test(handle.name)) throw Error("Save with a .qed extension.");
  return handle;
}

export async function writeLocal(
  handle: FileSystemFileHandle,
  raw: string,
  previous?: string,
) {
  if (
    handle.requestPermission &&
    (await handle.requestPermission({ mode: "readwrite" })) !== "granted"
  )
    throw Error("Write permission denied. Use Save As to choose another file.");
  if (
    previous !== undefined &&
    (await read(await handle.getFile())) !== previous &&
    !window.confirm(
      handle.name +
        " changed on disk. Overwrite those changes?\n\nCancel to keep both versions, then use Save As.",
    )
  )
    return false;
  const stream = await handle.createWritable();
  try {
    await stream.write(raw);
    await stream.close();
  } catch (error) {
    await stream.abort().catch(() => undefined);
    throw error;
  }
  return true;
}

export function download(name: string, raw: string) {
  const link = document.createElement("a");
  link.download = name + ".qed";
  link.href = URL.createObjectURL(
    new Blob([raw], { type: "text/plain;charset=utf-8" }),
  );
  link.click();
  setTimeout(() => {
    URL.revokeObjectURL(link.href);
  }, 60000);
}
