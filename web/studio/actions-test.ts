import assert from "node:assert/strict";
import { actionRows } from "./actions.ts";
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
const model = {
  check: {
    states: 3,
    steps: 3,
    all_hold: true,
    incomplete: [],
    notes: [],
    results: [],
    fired: [
      { unit: "Idle", count: 0 },
      { unit: "Add", count: 3 },
    ],
  },
};
const rows = actionRows(source, model);
assert.equal(
  actionRows(source, { check: { ...model.check, fired: [] } })[0]?.count,
  undefined,
);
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
assert.equal(lastChange({ steps }, 2, "total", read), 1);
assert.equal(lastChange({ steps }, 3, "total", read), 3);
assert.equal(
  lastChange({ steps }, 2, "saved", (s) => s.actors[0]?.vars.saved),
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

const run = { steps };
let reads = 0;
for (const step of [0, 1, 2, 3, 2, 0]) {
  assert.equal(
    lastChange(run, step, "Worker[2].saved", (s) => {
      reads++;
      return s.actors[0]?.vars.saved;
    }),
    0,
  );
  assert.equal(lastChange(run, step, "total", read), [0, 1, 1, 3][step]);
}
assert.equal(reads, 7);

const written: import("./types.ts").Trace = {
  steps: steps.map((s, i) => ({ ...s, writes: i === 2 ? { total: 9 } : {} })),
};
assert.equal(lastChange(written, 1, "total", read), 1);
assert.equal(lastChange(written, 2, "total", read), 2);
assert.equal(lastChange(written, 3, "total", read), 3);

const nested = `actor Gate:
  state Closed:
    urgent on Open(from: c) from net:
      if ready:
        # preserve this
        when (
ready)
        n += 1
      elif paused:
        n = 2
      else:
        n = 3
      state = Opened
  state Opened:
    action Reset:
      state = Closed
actor Client:
    process:
        loop:
            match msg:
                case Ping:
                    for i in ids:
                        send msg on net
                case Pong:
                    n = 0
expect "safe": always ready`;
const bodies = actionRows(nested, model);
assert.deepEqual(
  bodies.map((b) => b.name.split(" › ").at(-1)),
  [
    "urgent on Open(from: c) from net",
    "if ready",
    "elif paused",
    "else",
    "Reset",
    "process",
    "loop",
    "case Ping",
    "for i in ids",
    "case Pong",
  ],
);
assert.equal(bodies[0]?.blocks.length, 2);
assert.equal(bodies[1]?.prefix, "        ");
assert.equal(bodies[1].blocks.length, 2);
assert.equal(bodies[1].guard, "(\nready)");
assert.equal(bodies[4]?.name, "Gate › state Opened › Reset");
assert.equal(bodies[6]?.blocks.length, 1);
for (const b of bodies) {
  assert.equal(
    b.blocks.join("\n"),
    nested.split("\n").slice(b.start, b.end).join("\n"),
  );
  assert.equal(b.count, undefined);
}
