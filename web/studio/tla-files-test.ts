import assert from "node:assert/strict";
import { choose, moduleFor, readAnswer } from "./tla-files.ts";

const modules = ["Bank", "MC", "MCBank"];
assert.equal(moduleFor("MCBank.cfg", modules), "MCBank");
assert.equal(moduleFor("MCBank_small.cfg", modules), "MCBank");
assert.equal(moduleFor("MCsmall.cfg", modules), "MC");
assert.equal(moduleFor("other.cfg", modules), undefined);

const files = (...items: string[]) =>
  new Map(
    items.map((item) => {
      const [name = "", text = ""] = item.split("|");
      return [name, text] as const;
    }),
  );
const chosen = (...args: Parameters<typeof choose>) => {
  const { module, config, certain } = choose(...args);
  return [module, config, certain];
};

assert.deepEqual(chosen(files()), [undefined, undefined, false]);
assert.deepEqual(chosen(files("A.tla")), ["A", undefined, false]);
assert.deepEqual(chosen(files("A.cfg")), [undefined, "A.cfg", false]);
assert.deepEqual(chosen(files("A.tla", "x.cfg")), ["A", "x.cfg", true]);
// The .cfg with the name of a module comes first.
const several = files("Bank.tla", "MC.tla", "x.cfg", "MC.cfg");
assert.deepEqual(chosen(several), ["MC", "MC.cfg", false]);
assert.deepEqual(chosen(files("Bank.tla", "MC.tla", "MC.cfg")), [
  "MC",
  "MC.cfg",
  true,
]);
assert.deepEqual(chosen(files("Bank.tla", "MC.tla", "MC1.cfg")), [
  "MC",
  "MC1.cfg",
  false,
]);
// Without a name that fits: the module that no other one uses.
for (const use of [
  "EXTENDS Naturals, A",
  "EXTENDS Naturals,\n  A\nVARIABLE x",
  "I == INSTANCE A WITH x <- 1",
])
  assert.equal(choose(files("A.tla", "B.tla|" + use, "x.cfg")).module, "B");
const circle = files("A.tla|EXTENDS B", "B.tla|EXTENDS A", "x.cfg");
assert.equal(choose(circle).module, "A");
// A module inside a file may have its name.
assert.equal(choose(files("A.tla|INSTANCE A", "B.tla")).module, "A");

const own = { module: "Bank", config: "x.cfg" };
assert.deepEqual(chosen(several, own), ["Bank", "x.cfg", false]);
several.delete("x.cfg");
assert.deepEqual(chosen(several, own), ["Bank", "MC.cfg", false]);

const note = {
  file: "A.tla",
  from: 1,
  to: 2,
  line: 1,
  column: 2,
  severity: "error",
  message: "no",
  help: null,
};
for (const answer of [
  { qedo: "var x", notes: [note], map: [1] },
  { error: { ...note, help: "yes", more: 1 }, missing: ["B"] },
])
  assert.ok(readAnswer(JSON.stringify(answer)));
for (const answer of ["", "{}", '{"qedo":"x"}', '{"error":"x","missing":[]}'])
  assert.throws(() => readAnswer(answer));
