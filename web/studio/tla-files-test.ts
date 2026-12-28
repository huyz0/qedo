import assert from "node:assert/strict";
import { modelFolders, Unreadable, type Repo } from "./github.ts";
import { hasModules, partsOf, readModel, tlaModels } from "./tla-repo.ts";
import { choose, configFor, moduleFor, readAnswer } from "./tla-files.ts";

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

// What the reader picked stays, and a .cfg goes with the picked module.
const own = { module: "Bank", config: "x.cfg" };
assert.deepEqual(chosen(several, own), ["Bank", "x.cfg", false]);
const picked = { module: "Bank" };
const three = ["MC.tla", "Bank.tla", "MC.cfg"];
for (const config of ["Bank.cfg", "Bank2.cfg"]) {
  assert.deepEqual(chosen(files(...three, config), picked), [
    "Bank",
    config,
    false,
  ]);
  assert.equal(configFor("Bank", [...three, config], "MC.cfg"), config);
}
assert.equal(
  configFor("Bank", ["Bank.tla", "Bank.cfg", "Bank2.cfg"], "Bank2.cfg"),
  "Bank2.cfg",
);
assert.equal(configFor("Bank", three, "MC.cfg"), undefined);
assert.deepEqual(chosen(files(...three), picked), ["Bank", "MC.cfg", false]);
// A .cfg that comes later does not replace the one that is shown.
assert.deepEqual(
  chosen(files(...three, "Bank.cfg"), picked, {
    module: "Bank",
    config: "MC.cfg",
  }),
  ["Bank", "MC.cfg", false],
);
// A picked .cfg takes its module along, also one that comes later.
const mc = { config: "MC.cfg" };
const before = { module: "Bank", config: "Foo.cfg" };
assert.deepEqual(
  chosen(files("Up.tla", "Bank.tla", "Foo.cfg", "MC.cfg"), mc, before),
  ["Bank", "MC.cfg", false],
);
assert.deepEqual(
  chosen(files("Bank.tla", "Foo.cfg", "MC.cfg", "MC.tla"), mc, before),
  ["MC", "MC.cfg", false],
);
// What Studio chose stays too, whatever comes after it.
const small = { module: "Bank", config: "small.cfg" };
assert.deepEqual(
  chosen(files("Top.tla", "Bank.tla", "small.cfg", "Bank.cfg"), {}, small),
  ["Bank", "small.cfg", false],
);
// But a module that fits better, or the first .cfg, changes the module.
assert.deepEqual(
  chosen(
    files("A.tla", "MC.cfg", "MC.tla"),
    {},
    { module: "A", config: "MC.cfg" },
  ),
  ["MC", "MC.cfg", true],
);
assert.deepEqual(
  chosen(files("A.tla", "MC.tla|EXTENDS A", "x.cfg"), {}, { module: "A" }),
  ["MC", "x.cfg", false],
);

const repo: Repo = {
  host: "github",
  owner: "a",
  name: "b",
  ref: "main",
  commit: "",
  files: new Map(
    [
      "Top.tla",
      "app.cfg",
      "specs/Bank.tla",
      "specs/MC.tla",
      "specs/MC.cfg",
      "specs/MC2.cfg",
      "specs/x.cfg",
      "specs/sub/MC3.cfg",
      "tool/setup.cfg",
      "specs/a.qed",
      "target/A.tla",
      "target/A.cfg",
    ].map((path) => [path, 1]),
  ),
  links: new Set(),
  partial: false,
  texts: new Map(),
};
assert.deepEqual(modelFolders(repo, tlaModels(repo)), [
  ["", ["app.cfg"]],
  ["specs", ["specs/a.qed", "specs/MC.cfg", "specs/MC2.cfg", "specs/x.cfg"]],
]);
for (const [path, ...others] of [
  ["specs/MC2.cfg", "specs/MC.tla"],
  ["specs/x.cfg", "specs/Bank.tla", "specs/MC.tla"],
  ["app.cfg", "Top.tla"],
  ["specs/MC.tla", "specs/MC.cfg", "specs/MC2.cfg"],
])
  assert.deepEqual(partsOf(repo, path ?? ""), [path, ...others]);
for (const path of ["specs/Bank.tla", "tool/setup.cfg", "specs/a.qed", ""])
  assert.deepEqual(partsOf(repo, path), []);
assert.equal(hasModules(repo, "specs/MC.cfg", ["Nope", "Bank"]), true);
assert.equal(hasModules(repo, "specs/MC.cfg", ["Top"]), false);
// A link cannot be read, but it is there. A shortened list proves nothing.
const linked = { ...repo, links: new Set(["specs/L.tla"]) };
assert.equal(hasModules(linked, "specs/MC.cfg", ["L"]), true);
const partial = { ...repo, partial: true };
assert.equal(hasModules(partial, "specs/MC.cfg", ["Top"]), true);
assert.equal(hasModules(partial, "specs/MC.cfg", []), false);
// Files that the list lacks are answered by GitHub, here from `texts`.
const cut = (texts: string[], failing: string[] = []): Repo => {
  const answers = new Map(
    [...partial.files.keys(), ...texts].map((path) => [
      path,
      Promise.resolve(path),
    ]),
  );
  for (const path of ["specs/MC2.tla", "specs/x.tla", "far/A.tla", "far/A.cfg"])
    if (!answers.has(path)) {
      const answer = Promise.reject<string>(new Unreadable("not there"));
      answer.catch(() => undefined);
      answers.set(path, answer);
    }
  for (const path of failing) {
    const answer = Promise.reject<string>(Error("no connection"));
    answer.catch(() => undefined);
    answers.set(path, answer);
  }
  return { ...partial, texts: answers };
};
const found = async (at: Repo, path: string) => {
  const { files: read, sure } = await readModel(at, path);
  return [...read.map((f) => f.file + ("error" in f ? "!" : "")), sure];
};
const whole = { ...cut([]), partial: false };
assert.deepEqual(await found(whole, "specs/MC2.cfg"), [
  "MC2.cfg",
  "MC.tla",
  true,
]);
assert.deepEqual(await found(cut([]), "specs/MC.cfg"), [
  "MC.cfg",
  "MC.tla",
  true,
]);
assert.deepEqual(await found(cut(["specs/x.tla"]), "specs/x.cfg"), [
  "x.cfg",
  "x.tla",
  true,
]);
assert.deepEqual(await found(cut([], ["specs/x.tla"]), "specs/x.cfg"), [
  "x.cfg",
  "x.tla!",
  true,
]);
assert.deepEqual(await found(cut([]), "specs/MC2.cfg"), [
  "MC2.cfg",
  "MC.tla",
  false,
]);
assert.deepEqual(await found(cut(["far/A.tla", "far/A.cfg"]), "far/A.cfg"), [
  "A.cfg",
  "A.tla",
  true,
]);
assert.deepEqual(await found(cut(["far/A.tla", "far/A.cfg"]), "far/A.tla"), [
  "A.tla",
  "A.cfg",
  true,
]);
assert.deepEqual(await found(cut(["far/A.tla"]), "far/A.tla"), [false]);
// Another .cfg that fits does not hide the one with the name of the module.
const without = (texts: string[]) => {
  const at = cut(texts);
  return {
    ...at,
    files: new Map([...at.files].filter(([path]) => path !== "specs/MC.cfg")),
  };
};
assert.deepEqual(await found(without([]), "specs/MC.tla"), [
  "MC.tla",
  "MC.cfg",
  "MC2.cfg",
  true,
]);
const gone = without([]);
const no = Promise.reject<string>(new Unreadable("not there"));
no.catch(() => undefined);
gone.texts.set("specs/MC.cfg", no);
assert.deepEqual(await found(gone, "specs/MC.tla"), [
  "MC.tla",
  "MC2.cfg",
  false,
]);
// Too many files are not read.
const crowd = {
  ...repo,
  files: new Map(
    Array.from({ length: 40 }, (_, i) => "m/B" + i)
      .flatMap((name) => [name + ".tla", name + ".cfg"])
      .concat("m/any.cfg", "m/B.tla")
      .map((path) => [path, 1]),
  ),
};
await assert.rejects(readModel(crowd, "m/any.cfg"), /none of the 41 modules/);
const many = {
  ...crowd,
  files: new Map([...crowd.files].filter(([path]) => !/B\d+\.tla/.test(path))),
};
assert.deepEqual(await found(many, "m/B.tla"), [false]);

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
