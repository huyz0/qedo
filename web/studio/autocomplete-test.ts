import type { Page } from "playwright-core";
import assert from "node:assert/strict";

export async function testAutocomplete(page: Page) {
  const cm = page.locator("#editor .cm-content");
  const keys = page.keyboard;
  const menu = page.locator(".cm-tooltip-autocomplete");
  // An old list stays, disabled, until the new one is there.
  const current = page.locator(
    ".cm-tooltip-autocomplete:not(.cm-tooltip-autocomplete-disabled)",
  );
  const labels = async () => {
    await current.waitFor();
    return current.locator(".cm-completionLabel").allTextContents();
  };
  /** Takes the suggestion that is selected in a list that shows already. */
  const accept = async (key: "Enter" | "Tab") => {
    // For the first 25 ms of a list (`interactionDelay`), keys go into the text
    // and do not take a suggestion.
    await page.waitForTimeout(50);
    await keys.press(key);
  };
  const set = async (text: string) => {
    await cm.focus();
    await keys.press("Control+a");
    await keys.insertText(text);
    await keys.press("Escape");
    await menu.waitFor({ state: "hidden" });
  };
  const base =
    "type Phase = idle | waiting\ntype Message = Request | Response\nvar phase: Phase = idle\nactor Client count 2:\n    var ready: bool = false\n    process:\n        assert true\n";
  await set(base + 'expect "Safety": always Client[1]');
  await keys.type(".");
  assert.deepEqual(await labels(), ["ready", "id"]);
  assert.match(await page.locator(".suggestDocs").innerText(), /Line 5/);
  await keys.press("Escape");
  await keys.press("Control+Space");
  await labels();
  await menu.locator("li").first().click();
  assert.match(await cm.innerText(), /Client\[1\]\.ready$/);
  await set("var jar: 0..2 = 0\ncheck:\n    ");
  await keys.type("ign");
  assert.ok((await labels()).includes("ignore all but"));
  await set("var jar: 0..2 = 0\ncheck:\n    ignore all but ");
  await keys.press("Control+Space");
  assert.ok((await labels()).includes("jar"));
  await set(base + "action Begin:\n    when phase ");
  await keys.type("== ");
  const values = await labels();
  assert.ok(
    values.includes("idle") &&
      values.includes("waiting") &&
      !values.includes("Request"),
  );
  await keys.type("wai");
  await menu
    .locator(".cm-completionLabel")
    .getByText("wai", { exact: true })
    .waitFor();
  await accept("Enter");
  assert.match(await cm.innerText(), /phase == waiting$/);
  await set('model "Trial"\n\n');
  await keys.type("act");
  await menu
    .locator('li[aria-selected="true"]')
    .filter({ hasText: "snippet" })
    .waitFor();
  await page.locator(".suggestDocs").waitFor();
  await accept("Enter");
  await keys.type("Next");
  await keys.press("Tab");
  await keys.type("false");
  await keys.press("Tab");
  await keys.type("true");
  assert.match(
    await cm.innerText(),
    /action Next:\n    when false\n    assert true/,
  );
  await page
    .locator("#outline [data-kind=action]")
    .filter({ hasText: "Next" })
    .waitFor();
  await set("actor Worker:\n    process:\n        ");
  await keys.press("Alt+/");
  const body = await labels();
  assert.ok(
    body.includes("loop") && body.includes("then") && !body.includes("actor"),
  );
  await keys.press("Escape");
  await set('def double(n: 1..3) = n + n\nexpect "Bound": always ');
  await keys.type("dou");
  await labels();
  assert.match(
    await page.locator(".suggestDocs").innerText(),
    /double\(n: 1\.\.3\)/,
  );
  await accept("Tab");
  assert.match(await cm.innerText(), /always double$/);
  // A `fair` line names actions, and `fair` is a word only at its start.
  const kid =
    "var fair: 0..1 = 0\naction Go:\n    fair = 1\nactor Kid count 2:\n    var n: 0..1 = 0\n    action Up:\n        n = 1\n";
  await set(kid + "fair: Kid[1]");
  await keys.type(".");
  assert.deepEqual(await labels(), ["Up"]);
  await accept("Tab");
  assert.match(await cm.innerText(), /\nfair: Kid\[1\]\.Up$/);
  await set(kid + "strongly fair for each k in Kid: ");
  await keys.press("Alt+/");
  assert.deepEqual((await labels()).sort(), ["Go", "Kid", "k", "some"]);
  await keys.press("Escape");
  await keys.type("k.Up when ");
  await keys.press("Alt+/");
  const offered = await labels();
  assert.ok(offered.includes("fair") && offered.includes("k"), offered.join());
  await keys.press("Escape");
  await set(kid + "fair: some k in Kid: k");
  await keys.type(".");
  assert.deepEqual(await labels(), ["Up"]);
  await keys.press("Escape");
  await set(kid + "strongly fair for each k in Kid: ");
  await keys.type("k.Up or Go");
  const words = await page
    .locator("#editor .tok-keyword")
    .filter({ hasText: "fair" })
    .allTextContents();
  assert.deepEqual(words, ["strongly fair"]);
  await testSeveralTypes(page, set, labels, accept);
  await page.reload();
}

/** A type like `A or B`: its words, its values, and what a check says. */
async function testSeveralTypes(
  page: Page,
  set: (text: string) => Promise<void>,
  labels: () => Promise<string[]>,
  accept: (key: "Enter" | "Tab") => Promise<void>,
) {
  const keys = page.keyboard;
  const cm = page.locator("#editor .cm-content");
  const flavours = "type Flavour = chocolate | lemon\n";
  await set(`${flavours}var order: Flavour `);
  await keys.press("Alt+/");
  assert.deepEqual(await labels(), ["or"]);
  await accept("Enter");
  await keys.type(" ");
  await keys.press("Alt+/");
  const types = await labels();
  for (const type of ["Flavour", "bool", "set", "none"])
    assert.ok(types.includes(type), types.join());
  assert.ok(!types.includes("lemon"), types.join());
  await keys.press("Escape");
  await keys.type("1..3 = ");
  await keys.press("Alt+/");
  const values = await labels();
  assert.ok(values.includes("lemon"), values.join());
  await keys.press("Escape");
  await keys.type("lemon");
  assert.match(await cm.innerText(), /order: Flavour or 1\.\.3 = lemon$/);
  await set(`model "Orders"
${flavours}var order: Flavour or 1..3 = lemon
action Next:
    order = 1 if order in Flavour else order + 1
expect "a name": always order in Flavour`);
  const failed = page
    .locator("#results .checkRow")
    .filter({ hasText: "fails" });
  await failed.filter({ hasText: "a name" }).getByText("Replay").click();
  await page.getByText("Trace 0 / 1").waitFor();
  await failed.filter({ hasText: "no runtime errors" }).click();
  const error =
    "`order` would become 4; its type is {chocolate, lemon} or 1..3";
  await page.getByText(error).first().waitFor();
  await set(`${flavours}var sold: `);
  await keys.press("Alt+/");
  assert.ok((await labels()).includes("partial map"));
  await keys.type("part");
  assert.deepEqual(await labels(), ["partial map"]);
  await accept("Enter");
  assert.match(await cm.innerText(), /sold: partial map$/);
  await set(`model "Shop"
${flavours}var sold: partial map Flavour to 0..2 = {}
action Sell(f: Flavour):
    sold[f] = 1
expect "not both": always len(sold) < 2`);
  await failed.filter({ hasText: "not both" }).getByText("Replay").click();
  await page.getByText("Trace 0 / 2").waitFor();
}
