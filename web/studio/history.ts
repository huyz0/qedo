import { parse } from "./machine.ts";
import type { Trace, State } from "./types.ts";
import { atIndex } from "./guards.ts";

// Keep one known interval per field so playing a long run does not repeatedly
// scan its entire prefix for values that have stayed constant.
const intervals = new WeakMap<
  Trace,
  Map<string, { first: number; last: number }>
>();

export function writeLine(trace: Trace, step: number, key: string) {
  const writes = atIndex(trace.steps, step).writes;
  const name = key.replace(/^channel:/, "");
  return writes && Object.hasOwn(writes, name) ? writes[name] : undefined;
}

// Imported traces and implicit changes can lack instruction metadata.
export function lastChange(
  trace: Trace,
  step: number,
  key: string,
  read: (state: State) => unknown,
) {
  let fields = intervals.get(trace);
  if (!fields) {
    fields = new Map();
    intervals.set(trace, fields);
  }
  const previous = fields.get(key);
  if (previous && previous.first <= step && step <= previous.last)
    return previous.first;
  const current = JSON.stringify(read(atIndex(trace.steps, step).state));
  let first = step;
  while (
    first > 0 &&
    writeLine(trace, first, key) === undefined &&
    JSON.stringify(read(atIndex(trace.steps, first - 1).state)) === current
  ) {
    first--;
    if (previous?.last === first) {
      first = previous.first;
      break;
    }
  }
  fields.set(key, { first, last: step });
  return first;
}

// Recognize a direct snapshot immediately before a named suspension. Only
// flag it while that actor is still suspended at the corresponding label.
export function snapshots(source: string) {
  const { clean, top } = parse(source);
  const copies = new Map<string, string>();
  for (const [index, line] of top.entries()) {
    const actor = /^actor\s+(\w+)/.exec(atIndex(clean, line))?.[1];
    if (!actor) continue;
    const body = clean.slice(line + 1, top[index + 1]).filter(Boolean);
    for (const [i, s] of body.entries()) {
      const read = /^(\s+)(\w+)\s*=\s*(\w+)$/.exec(s);
      const wait = /^(\s+)then\s+(\w+)$/.exec(body[i + 1] ?? "");
      if (read && wait && read[1] === wait[1]) {
        copies.set([actor, wait[2], read[2]].join("."), atIndex(read, 3));
      }
    }
  }
  return (state: State, a: State["actors"][number], key: string) => {
    if (!a.at || a.done || a.crashed) return;
    const global = copies.get(
      [a.copy.replace(/\[\d+\]$/, ""), a.at, key].join("."),
    );
    if (
      global &&
      !Object.hasOwn(a.vars, global) &&
      Object.hasOwn(state.globals, global) &&
      JSON.stringify(a.vars[key]) !== JSON.stringify(state.globals[global])
    )
      return global;
  };
}
