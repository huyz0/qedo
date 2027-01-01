import { parse } from "./machine.ts";
import { atIndex } from "./guards.ts";
import type { Model } from "./types.ts";

export function actionRows(source: string, model: Pick<Model, "check">) {
  const { clean, lines, heads } = parse(source);
  // Multiple choices can reach the same successor and share a graph edge.
  const byName = new Map(
    model.check.fired?.map(({ unit, count }) => [unit, count]),
  );
  // Follow logical lines only. A sibling or ancestor ends a body, even
  // when it is another handler inside the same state.
  type Scope = {
    line: number;
    name: string;
    depth: number;
    end: number;
    kind: "actor" | "state" | "step" | "branch" | "match";
    unit?: string;
  };
  const scopes: Scope[] = [];
  const stack: Scope[] = [];
  for (const [line, next] of heads) {
    const depth = atIndex(clean, line).search(/\S/);
    if (depth < 0) continue;
    while (stack.length && atIndex(stack, stack.length - 1).depth >= depth) {
      atIndex(stack, stack.length - 1).end = line;
      stack.pop();
    }
    const parent = stack.at(-1);
    const head = clean.slice(line, next).join(" ").trim();
    if (!head.endsWith(":")) continue;
    const label = head.slice(0, -1).trim();
    const action = /^(?:urgent\s+)?action\s+(\w+)/.exec(label);
    const actor = /^actor\s+(\w+)/.exec(label);
    let kind: Scope["kind"];
    let name = label;
    if (!depth && actor) {
      kind = "actor";
      name = atIndex(actor, 1);
    } else if (!depth && action) {
      kind = "step";
      name = atIndex(action, 1);
    } else if (parent?.kind === "actor" || parent?.kind === "state") {
      if (/^state\s+\w+/.test(label)) kind = "state";
      else if (action || /^(?:urgent\s+)?(?:process|on)\b/.test(label)) {
        kind = "step";
        if (action) name = atIndex(action, 1);
      } else continue;
    } else if (parent && /^(if|elif|else|for|loop|case|match)\b/.test(label)) {
      kind = /^match\b/.test(label) ? "match" : "branch";
    } else continue;
    const scope: Scope = {
      line,
      depth,
      kind,
      end: lines.length,
      name: parent ? parent.name + " › " + name : name,
    };
    if (!depth && action) scope.unit = name;
    stack.push(scope);
    if (kind === "step" || kind === "branch") scopes.push(scope);
  }

  return scopes.flatMap(({ line, name, unit, end, kind }) => {
    const start = heads.get(line) ?? line + 1;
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
    const prefix = atIndex(lines, atIndex(starts, 0)).slice(0, indent);
    starts[0] = start;
    return [
      {
        name,
        prefix,
        nested: kind === "branch",
        line,
        start,
        end,
        guard: guards.join("\n") || "—",
        effect: effects.join("\n") || "—",
        blocks: starts.map((from, k) =>
          lines.slice(from, starts[k + 1] ?? end).join("\n"),
        ),
        count: unit ? byName.get(unit) : undefined,
      },
    ];
  });
}
