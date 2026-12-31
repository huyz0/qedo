import assert from "node:assert/strict";
import { actionRows, globalSpace } from "./actions.ts";
import { lastChange, snapshots } from "./history.ts";
import type { State } from "./types.ts";

const source = `var total: -1..2 = 0
var ready: bool = true
action Add(n: 1..2):
    # Check the upper bound
    when ready and total + n <= 2
    total += n

# Keep the following declaration
action Idle:
    when false
    ready = false`;
assert.equal(globalSpace(source), 8n);
assert.equal(globalSpace("var n: 2..1 = 1"), undefined);
assert.equal(globalSpace("var n: 0..MAX = 1"), undefined);
assert.equal(globalSpace("var n: 0..9007199254740992 = 1"), 9007199254740993n);
const model = {
  units: [{ name: "Idle" }, { name: "Add" }],
  check: {
    states: 3,
    steps: 3,
    all_hold: true,
    incomplete: [],
    notes: [],
    results: [],
    explorer: { initial: 0, index: 0, counts: Uint32Array.of(0, 3) },
  },
};
const rows = actionRows(source, model);
assert.deepEqual(
  rows.map((r) => [r.name, r.guard, r.effect, r.count]),
  [
    ["Add", "ready and total + n <= 2", "total += n", 3],
    ["Idle", "false", "ready = false", 0],
  ],
);
assert.equal(rows[0]?.blocks.length, 2);
assert.equal(
  rows[0].blocks.join("\n"),
  source.split("\n").slice(3, 6).join("\n"),
);
assert.equal(rows[0].end, 6);
assert.equal(actionRows("action Empty:", model).length, 0);
const stale = snapshots(`actor Worker count 2:
    process:
        saved = total
        then write
        total = saved + 1`);
const actor = { copy: "Worker[2]", at: "write", vars: { saved: { v: 0 } } };
const steps = [0, 1, 1, 0].map((v) => ({
  text: "",
  state: { globals: { total: { v } }, actors: [actor], channels: [] },
}));
const read = (s: State) => s.globals.total;
assert.equal(lastChange({ steps }, 2, read), 1);
assert.equal(lastChange({ steps }, 3, read), 3);
assert.equal(
  lastChange({ steps }, 2, (s) => s.actors[0]?.vars.saved),
  0,
);
const state = steps[1]?.state;
assert.ok(state);
assert.equal(stale(state, actor, "saved"), "total");
assert.equal(stale(state, { ...actor, at: "read" }, "saved"), undefined);
assert.equal(
  stale(state, { ...actor, vars: { saved: { v: 1 } } }, "saved"),
  undefined,
);
