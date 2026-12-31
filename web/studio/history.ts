import { parse } from "./machine.ts";
import type { Trace, State } from "./types.ts";
import { atIndex } from "./guards.ts";

// Trace frames record values, so an assignment of the same value is invisible.
export function lastChange(
  trace: Trace,
  step: number,
  read: (state: State) => unknown,
) {
  const current = JSON.stringify(read(atIndex(trace.steps, step).state));
  while (
    step > 0 &&
    JSON.stringify(read(atIndex(trace.steps, step - 1).state)) === current
  )
    step--;
  return step;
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
