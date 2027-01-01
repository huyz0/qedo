import { parse } from "./machine.ts";
import { atIndex } from "./guards.ts";
import type { Model } from "./types.ts";

export function actionRows(source: string, model: Pick<Model, "check">) {
  const { clean, lines, top, heads } = parse(source);
  // Multiple choices can reach the same successor and share a graph edge.
  const byName = new Map(
    model.check.fired?.map(({ unit, count }) => [unit, count]),
  );
  return top.flatMap((line, i) => {
    const match = /^action\s+(\w+)\b/.exec(atIndex(clean, line));
    if (!match) return [];
    const name = atIndex(match, 1);
    const start = heads.get(line) ?? line + 1;
    let end = top[i + 1] ?? lines.length;
    while (end > start && !clean[end - 1]) end--;
    const guards: string[] = [],
      effects: string[] = [];
    if (start >= end) return [];
    const indent = clean.slice(start, end).find(Boolean)?.search(/\S/);
    const starts: number[] = [];
    for (let j = start; j < end;) {
      const next = heads.get(j) ?? j + 1;
      const statement = clean.slice(j, next).join("\n").trim();
      if (statement) {
        if (
          atIndex(clean, j).search(/\S/) === indent &&
          !/^(else|elif)\b/.test(statement)
        )
          starts.push(j);
        if (
          atIndex(clean, j).search(/\S/) === indent &&
          /^when\s/.test(statement)
        )
          guards.push(statement.slice(5).trim());
        else effects.push(statement);
      }
      j = next;
    }
    if (!starts.length) return [];
    starts[0] = start;
    return [
      {
        name,
        line,
        start,
        end,
        guard: guards.join("\n") || "—",
        effect: effects.join("\n") || "—",
        blocks: starts.map((from, k) =>
          lines.slice(from, starts[k + 1] ?? end).join("\n"),
        ),
        count: byName.get(name),
      },
    ];
  });
}
