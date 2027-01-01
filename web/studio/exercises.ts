import { code } from "./machine.ts";
import { lessons } from "./lessons.ts";
import { atIndex, required } from "./guards.ts";
import type { Draft, Model, UI } from "./types.ts";

function repair(
  id: string,
  title: string,
  question: string,
  hint: string,
  explanation: string,
  original: string,
  choices: string[],
) {
  const lesson = required(
    lessons.find((l) => l.name === id),
    id,
  );
  const lines = lesson.source.split("\n").map(code);
  const line = lines.findIndex((s) => s.trim() === original);
  const prefix = atIndex(lines, line).slice(0, -original.length);
  const variants = choices.map((choice) => {
    const body = lines.slice();
    if (choice) body[line] = prefix + choice;
    else body.splice(line, 1);
    return body
      .join("\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd();
  });
  const target = atIndex(variants, 0)
    .split("\n")
    .findIndex((s) => s.trim() === choices[0]);
  return { id, title, question, hint, explanation, choices, variants, target };
}

const tasks = [
  repair(
    "lost-update",
    "Keep both increments",
    "Replay the failure. Which change keeps the second worker from overwriting an increment?",
    "Another worker can run at a step boundary. Look between the read and the write.",
    "The read and write now run in one step. Each worker reads the result of the previous increment.",
    "then write",
    ["then write", "snapshot = 0", ""],
  ),
  repair(
    "buffer",
    "Fill the buffer",
    "The producer stops one item early. Let it fill the buffer without exceeding capacity.",
    "The guard runs before the append. How many items can already be present?",
    "With one slot free the producer can append. Once the buffer is full it must wait.",
    "when len(buffer) < Capacity",
    [
      "when len(buffer) < Capacity - 1",
      "when len(buffer) < Capacity",
      "when len(buffer) <= Capacity",
    ],
  ),
  repair(
    "two-phase",
    "Require both votes",
    "The coordinator sometimes commits after a rejection. Choose a condition that still lets unanimous votes commit.",
    "After two votes, one approval also means one rejection.",
    "Two approvals imply that neither participant rejected the transaction.",
    "if approvals == 2:",
    ["if approvals == 1:", "if approvals == 0:", "if approvals == 2:"],
  ),
  repair(
    "peterson",
    "Protect the critical section",
    "Prevent simultaneous entry without blocking both processes.",
    "A process can enter if its peer is uninterested or if it has priority.",
    "When both processes are interested, the turn gives priority to exactly one of them.",
    "when not interested[other(me)] or turn == me.id",
    [
      "when true",
      "when not interested[other(me)] or turn == me.id",
      "when false",
    ],
  ),
  repair(
    "quorum",
    "Reach a decision",
    "Connect the two conditions so every vote sequence eventually reaches a decision.",
    "A majority can settle the vote early. A rejection needs all three votes.",
    "Either a majority has voted yes, or all votes are in and fewer than two are yes.",
    "or (",
    ["and (", "and not (", "or ("],
  ),
];

export function classroom(
  {
    $,
    esc,
    modal,
    dialog,
    toast,
  }: Pick<UI, "$" | "esc" | "modal" | "dialog" | "toast">,
  create: (name: string, source: string) => Draft,
  show: (draft: Draft) => void,
  apply: (source: string) => void,
  reveal: (line: number) => void,
  exists: (draft: Draft) => boolean,
) {
  const drafts = new Map<number, Draft>();
  const indices = new WeakMap<Draft, number>();
  const solved = new Set<number>();
  const panel = $("exercise");
  function start(index: number, fresh = false) {
    const task = atIndex(tasks, index);
    let draft = drafts.get(index);
    if (fresh || !draft || !exists(draft)) {
      draft = create("practice-" + task.id, atIndex(task.variants, 0));
      drafts.set(index, draft);
      indices.set(draft, index);
    }
    if (dialog.open) dialog.close();
    show(draft);
  }
  function menu() {
    modal(
      "Guided exercises",
      `<section id="practiceList"><p>Fix five models in your browser. Choose a line to try, then inspect the check results. Progress lasts until you reload.</p><b>${solved.size} of ${tasks.length} solved</b>${tasks.map((task, i) => `<button type="button"><span>${i + 1}. ${esc(task.title)}</span><small>${solved.has(i) ? "Solved" : drafts.has(i) && exists(required(drafts.get(i), "draft")) ? "Resume" : "Start"}</small></button>`).join("")}</section>`,
    );
    $("practiceList")
      .querySelectorAll("button")
      .forEach((b, i) => {
        b.onclick = () => {
          start(i);
        };
      });
  }
  $("exercises").onclick = menu;

  function update(draft: Draft, check?: Model["check"], error?: string) {
    const index = indices.get(draft);
    panel.hidden = index === undefined;
    if (index === undefined) {
      panel.replaceChildren();
      return;
    }
    const task = atIndex(tasks, index);
    const choice = task.variants.indexOf(draft.source);
    const done =
      choice >= 0 &&
      check?.all_hold &&
      !check.error &&
      !check.incomplete.length &&
      check.results.length > 0;
    if (done) solved.add(index);
    const failed = check?.results.find((r) => r.verdict === "fails");
    const message =
      choice < 0
        ? "Custom edits are safe in this draft. Undo them or start a new copy to resume guided choices."
        : error
          ? "Validation stopped. " + error
          : done
            ? "Solved. " + task.explanation
            : failed
              ? "Check failed · " +
                failed.name +
                (failed.trace ? " — open Replay in Validation." : "")
              : check
                ? "The check is incomplete. Try another choice."
                : "Waiting for validation…";
    const hintOpen =
      panel.dataset.index === String(index) &&
      panel.querySelector("details")?.open;
    panel.dataset.index = String(index);
    panel.innerHTML = `<div><button type="button" id="allTasks">Exercises · ${index + 1}/${tasks.length}</button><b>${esc(task.title)}</b></div>
    <p>${esc(task.question)}</p>
    ${choice >= 0 ? `<div class="patches" role="group" aria-label="Choose a replacement">${task.choices.map((code, i) => `<button type="button" aria-pressed="${String(i === choice)}">${esc(code || "Remove this line")}</button>`).join("")}</div>` : ""}
    <p role="status" class="${done ? "ok" : ""}">${esc(message)}</p>
    <div>${done ? `<button type="button" id="continueTask" class="primary">${solved.size === tasks.length ? "View results" : "Next exercise"}</button>` : "<details><summary>Hint</summary>" + esc(task.hint) + "</details>"}
    ${choice >= 0 ? '<button type="button" id="findTask">Show line</button>' : ""}
    <button type="button" id="freshTask">New copy</button></div>`;
    const details = panel.querySelector("details");
    if (details && hintOpen) details.open = true;
    $("allTasks").onclick = menu;
    $("freshTask").onclick = () => {
      start(index, true);
    };
    if (choice >= 0)
      $("findTask").onclick = () => {
        reveal(task.target + 1);
      };
    panel
      .querySelectorAll<HTMLButtonElement>(".patches button")
      .forEach((b, i) => {
        b.onclick = () => {
          if (draft.source !== task.variants[choice]) return;
          apply(atIndex(task.variants, i));
          reveal(task.target + 1);
        };
      });
    if (done)
      $("continueTask").onclick = () => {
        const next = tasks.findIndex((_, i) => i > index && !solved.has(i));
        const remaining =
          next < 0 ? tasks.findIndex((_, i) => !solved.has(i)) : next;
        if (remaining < 0) menu();
        else start(remaining);
      };
  }
  return {
    update,
    link(id: string) {
      const i = tasks.findIndex((t) => t.id === id);
      if (i < 0) toast("No exercise named " + id + ".");
      else start(i);
    },
  };
}
