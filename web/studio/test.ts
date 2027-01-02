import { testExercises } from "./exercises-test.ts";
import { testSweep } from "./sweep-test.ts";
import { testActions } from "./action-browser-test.ts";
import { testDebugger } from "./debugger-test.ts";
import { testRepositories } from "./github-test.ts";
import { testLinks } from "./links-test.ts";
import { testLocalFiles } from "./local-files-test.ts";
import { testTla } from "./tla-test.ts";
import { visibleBox } from "./test-helpers.ts";
import { testAutocomplete } from "./autocomplete-test.ts";
import { testRename } from "./rename-test.ts";
import { testPorts } from "./ports-test.ts";
import { testOrthogonal } from "./orthogonal-test.ts";
import { testTransitions } from "./transition-test.ts";
import { testPositions } from "./positions-test.ts";
import { testHierarchy } from "./hierarchy-test.ts";
import { testGrouping } from "./grouping-test.ts";
import { testExplorer } from "./explorer-test.ts";
import { testAppearance } from "./appearance-test.ts";
import { testEditorBatch } from "./editor-batch-test.ts";
import { testFixAll } from "./fix-all-test.ts";
import { testFixSurfaces } from "./fix-surfaces-test.ts";
import { testQuickFixes } from "./quick-fix-test.ts";
import { testProblems } from "./problem-test.ts";
import { testPanels } from "./panels-test.ts";
import { testValidationNavigation } from "./validation-test.ts";
import { testSelection } from "./selection-test.ts";
import { testFolding } from "./folding-test.ts";
import { testExpressions } from "./expression-test.ts";
import { testFlow } from "./flow-test.ts";
import { testSystem } from "./system-test.ts";
import { exerciseBuilder } from "./builder-test.ts";
import { chromium } from "playwright-core";
import assert from "node:assert/strict";
// Bank reports omit source metadata or emit null when no field or branch applies.
import { failedRun, readReplay } from "./replay.ts";
const report = {
  format: "qedo-studio/1",
  source: "transfer",
  path: "Bank.java",
  model: "var x: bool = false",
  runs: [
    {
      status: "OK",
      message: "done",
      steps: [{ action: "transfer", roles: [], values: {}, text: "transfer" }],
    },
  ],
};
const site = { line: 1, column: 1, endLine: 1, endColumn: 9, role: "action" };
const replayWith = (metadata: Record<string, unknown>) =>
  readReplay(
    JSON.stringify({
      ...report,
      actions: { transfer: [{ ...site, ...metadata }] },
    }),
  );
assert.equal(replayWith({}).actions.transfer?.[0]?.role, "action");
assert.equal(
  replayWith({ field: null, branch: null }).actions.transfer?.[0]?.field,
  null,
);
assert.throws(() => replayWith({ field: "invalid" }), /Expected qedo-studio/);
// An event of a log that names no numbered copy, as the first and the last.
const start = { action: "initial state", branch: null, failed: false };
const logged = readReplay(
  JSON.stringify({
    ...report,
    actions: { "initial state": [site] },
    runs: [
      {
        status: "INCOMPLETE",
        message: "",
        steps: [{ ...start, roles: ["var"], text: "", values: {} }],
      },
    ],
  }),
);
assert.equal(logged.runs[0]?.steps[0]?.branch, null);
const statuses =
  "PROVED CONFORMS UNKNOWN COUNTEREXAMPLE DEVIATES BREAKS INCOMPLETE";
assert.deepEqual(
  statuses
    .split(" ")
    .filter((status) => failedRun({ status, message: "", steps: [] })),
  ["COUNTEREXAMPLE", "DEVIATES", "BREAKS", "INCOMPLETE"],
);

const browser = await chromium.launch({ channel: "chrome", headless: true });
try {
  const page = await browser.newPage({
    viewport: { width: 1440, height: 900 },
  });
  const pageErrors: string[] = [];
  page.on("pageerror", (e) => {
    pageErrors.push(e.stack ?? e.message);
    console.error(e);
  });
  page.setDefaultTimeout(4000);
  await page.goto(new URL("./dist/index.html", import.meta.url).href);
  await page.waitForSelector(".node", { state: "attached" });
  await page.evaluate(() => document.fonts.ready);
  const first = await visibleBox(page.locator(".cm-line").first());
  const number = await visibleBox(page.locator(".cm-activeLineGutter").first());
  assert.ok(Math.abs(first.y - number.y) < 2);
  await page.screenshot({ path: "dist/dark.png" });
  await page.locator("#files .file button").getByText("request-reply").click();
  await page.click("#graph");
  await page.waitForSelector('#canvas [data-state="25"]');
  assert.equal(await page.locator("#canvas .node").count(), 26);
  assert.equal(await page.locator("#canvas path[data-from]").count(), 42);
  await page.hover('#canvas [data-state="0"]');
  assert.equal(await page.locator("#canvas .linkedEdge").count(), 2);
  await page.click("#labels");
  assert.equal(await page.locator("#canvas .edgeTag").count(), 42);
  assert.ok(
    await page
      .locator("#canvas .edgeTag, #canvas .node")
      .evaluateAll((items) => {
        const boxes = items.map((item) => item.getBoundingClientRect());
        return boxes.every((a, i) =>
          boxes
            .slice(i + 1)
            .every(
              (b) =>
                a.right <= b.left ||
                b.right <= a.left ||
                a.bottom <= b.top ||
                b.bottom <= a.top,
            ),
        );
      }),
  );
  await page.click("#labels");
  await page.click("#plus");
  await page.click("#fit");
  await page.click("#next");
  assert.match(await page.innerText("#controls"), /State 2 of 26/);
  await page.click('#canvas [data-state="25"]');
  assert.equal(await page.locator("#canvas code:text-is('served')").count(), 2);
  await page.click("#examples");
  await page.locator("#topics button").filter({ hasText: "Peterson" }).click();
  await page.click("#showGraph");
  await page.waitForSelector('#lessonGraph [data-state="19"]');
  assert.equal(await page.locator("#lessonGraph path[data-from]").count(), 34);
  await page.reload();
  await testLinks(page);
  await testDebugger(page);
  await testRepositories(page);
  await testLocalFiles(page);
  await testTla(browser);
  await testHierarchy(page);
  await testPositions(page);
  await testTransitions(page);
  await testOrthogonal(page);
  await testPorts(page);
  await testRename(page);
  await testAutocomplete(page);
  await testGrouping(page);
  await testExplorer(page);
  await testAppearance(page);
  await testEditorBatch(page);
  await testFixAll(page);
  await testFixSurfaces(page);
  await testQuickFixes(page);
  await testProblems(page);
  await testPanels(page);
  await testValidationNavigation(page);
  await testSelection(page);
  await exerciseBuilder(page);
  await testSystem(page);
  await testFlow(page);
  await testExpressions(page);
  await testFolding(page);
  await page.click("#graph");
  await page.click("#next");
  assert.match(await page.innerText("#controls"), /State 2/);
  await page.click("#theme");
  await page.mouse.move(0, 0);
  assert.equal(
    await page
      .locator("#save")
      .evaluate((e) => getComputedStyle(e).backgroundColor),
    "rgb(255, 255, 255)",
  );
  await page.screenshot({ path: "dist/light.png" });
  await page.click("#files .file:first-child button:last-child");
  await page.click("#delete");
  assert.match(await page.innerText("dialog"), /Delete traffic-light/);
  await page.click("#close");
  await page.click("#add");
  await page.fill("#name", "trial");
  await page.press("#name", "Enter");
  const edit = async (text: string) => {
    await page.click(".cm-content");
    await page.keyboard.press("Control+a");
    await page.keyboard.insertText(text);
  };
  for (const [engine, bound, status, evidence] of [
    ["induct", 3, "Proved", "PROVED · limit"],
    ["symbolic", 2, "Failed", "Up: x = 2"],
    ["symbolic", 3, "Incomplete", "BOUNDED · limit"],
  ] as const) {
    await edit(`var x: 0..2 = 0
action Up:
    x = (x + 1) mod 3
expect "limit": always x < ${bound}
check:
    engine ${engine}`);
    await page.click("#validate");
    await page
      .locator("#results")
      .getByText(evidence)
      .first()
      .waitFor({ timeout: 16000 });
    assert.equal(await page.innerText("#badge"), status);
    assert.equal(await page.locator("#canvas .node").count(), 0);
    const replay = page.getByRole("button", { name: "Replay limit" });
    if (status === "Failed") {
      await replay.click();
      assert.match(await page.innerText("#controls"), /Trace 0 \/ 2/);
      await page.click("#next");
      await page.click("#next");
      assert.match(await page.innerText("#controls"), /Trace 2 \/ 2/);
      assert.equal(await page.innerText("#canvas article code"), "2");
      assert.equal(
        await page.locator("#canvas .history").getAttribute("data-line"),
        "3",
      );
      await page.click("#reset");
      assert.equal(await page.innerText("#canvas article code"), "0");
    } else assert.equal(await replay.count(), 0);
  }
  await edit(`const N = 4
var a: 0..N = N
var b: 0..N = 0
action Move:
    when a > 0
    a = a - 1
    b = b + 1
done when a == 0
expect "total": conserved a + b
check:
    N in 4..5`);
  await page.click("#validate");
  await page
    .locator("#results")
    .getByText("for every N")
    .waitFor({ timeout: 16000 });
  assert.equal(await page.locator("#model option").count(), 2);
  await page.selectOption("#model", "1");
  assert.match(await page.innerText("#results"), /for every N/);
  assert.match(
    await page
      .locator("#results button")
      .filter({ hasText: "total" })
      .first()
      .innerText(),
    /Proved for all admissible values of N/,
  );
  await page.selectOption("#model", "0");
  await edit("var x: 0..1 = 0\naction Up:\n    when x < 1\n    x += 1");
  await page.click("#saveOptions");
  await page.click("#snapshot");
  await page.waitForSelector(".node", { state: "attached" });
  await page.click("#results .bad");
  assert.equal(await page.locator("#canvas article ul").count(), 0);
  await page.click("#next");
  assert.match(
    await page.innerText('#canvas ul[aria-label="What each one waits for"]'),
    /^Up waits for `x < 1` \(line 3\), but x = 1 since step 1 \(Up\)$/,
  );
  const cycle = page.locator("#canvas .waitCycle");
  assert.equal(await cycle.count(), 0);
  await edit(`actor R count 3:
    var ready: bool = false
    process:
        when R[me.id mod 3 + 1].ready`);
  await page.click("#validate");
  await page.click("#results .bad");
  assert.deepEqual(await cycle.locator("li").allTextContents(), [
    "R[1]",
    "R[2]",
    "R[3]",
  ]);
  await visibleBox(cycle);
  assert.equal(await page.locator(".sampleRate").count(), 0);
  await edit(`var x: 0..1 = 0
action Set:
    x = 1
expect "limit": always x == 0
check:
    engine simulate
    runs 20
    seed 7
    max depth 3`);
  await page.click("#validate");
  assert.equal(
    await page.innerText("#results .sampleRate"),
    "violated in 20 of 20 sampled runs (100.00%) · random, seed 7",
  );
  // A run stays in the graph, whose states can have the other name.
  await edit(
    'type Lamp = left | right\nvar lit: set of Lamp = {}\nvar last: Lamp or none = none\naction Light(l: Lamp):\n    when l not in lit\n    lit = lit | {l}\n    last = l\nexpect "one": always len(lit) < 2',
  );
  await page.click("#validate");
  await page.click(".checkRow button:has-text('Replay')");
  await page.click("#next");
  await page.click("#next");
  await page.click("#graph");
  assert.equal(await page.locator("#canvas .node").count(), 3);
  await page.waitForSelector('#canvas [data-state="2"].selected');
  await page.click("#graph");
  await edit("var x: 5..1 = 5");
  await page.click("#validate");
  await page.waitForSelector("#results .bad");
  await page.click("#saveOptions");
  await page.click("#load");
  await page
    .getByRole("button", { name: "trial.qed", exact: true })
    .last()
    .click();
  await page.click("dialog .primary");
  await page.waitForSelector(".node", { state: "attached" });
  assert.equal(await page.locator(".node").count(), 2);
  await page.click("#files .file:nth-child(3) button");
  await page.waitForSelector("#results .bad");
  await page.click("#results .bad");
  await page.waitForSelector("#expressions .linkedNode");
  assert.match(
    await page.innerText("#editor .cm-linkedLine"),
    /cars and people/,
  );
  await page.click(".checkRow button:has-text('Replay')");
  await page.click("#next");
  assert.match(await page.innerText("#controls"), /Trace 1/);
  await page.reload();
  await page.waitForSelector(".node", { state: "attached" });
  assert.doesNotMatch(await page.innerText("#files"), /trial/);
  await page.setViewportSize({ width: 390, height: 844 });
  await page.screenshot({ path: "dist/mobile.png" });
  await page.setViewportSize({ width: 1440, height: 900 });
  await testActions(page);
  await testSweep(page);
  await testExercises(page);
  assert.deepEqual(pageErrors, [], "Uncaught Studio exceptions");
  console.log("Studio smoke tests passed");
} finally {
  await browser.close();
}
