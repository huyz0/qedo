import assert from "node:assert/strict";
import type { Page } from "playwright-core";
export async function testActions(page: Page) {
  const url = new URL("./dist/index.html", import.meta.url);
  url.hash = new URLSearchParams({
    source:
      "var x: 0..2 = 0\naction Up(n: 1..2):\n    when x < 2\n    x += n - n + 1\naction Stop:\n    when false\n    x = 0",
  }).toString();
  await page.goto(url.href);
  const table = page.getByRole("button", { name: "Action table" });
  await table.click();
  const rows = page.locator(".actionTable tbody tr");
  assert.deepEqual(await rows.first().locator("td").allTextContents(), [
    "Up",
    "x < 2",
    "x += n - n + 1",
    "4",
  ]);
  assert.equal(
    await page.locator(".actionTable .unfired td:last-child").innerText(),
    "0",
  );
  await rows.first().getByRole("button").click();
  await page.locator("#actionBody textarea").first().fill("    when x < 1");
  await page.getByRole("button", { name: "Apply and check" }).click();
  await table.click();
  assert.equal(await rows.first().locator("td").last().innerText(), "2");
  await page.click("#close");
  url.hash = "example=lost-update";
  await page.goto(url.href);
  await page
    .locator(".checkRow")
    .filter({ hasText: "Both increments survive" })
    .getByText("Replay")
    .click();
  for (let i = 0; i < 3; i++) await page.click("#next");
  await page.getByText("Changed since read · total").waitFor();
  // Saving zero over the initial zero still has a source location.
  await page.locator("#canvas .history[data-change='2'][data-line]").click();
  assert.match(await page.innerText("#controls"), /Trace 2/);
  assert.match(
    await page.innerText("#editor .cm-linkedLine"),
    /snapshot = total/,
  );

  url.hash = new URLSearchParams({
    source:
      'var x: 0..2 = 0\nvar y: 0..2 = 1\nactor A:\n    var saved: 0..4 = 0\n    process:\n        let firstRead = x\n        let combined = firstRead + y\n        saved = combined\n        then wait\n        x = 1\n        y = 0\n        then refresh\n        saved = x + y\n        then finish\n        x = 2\nexpect "small": always x < 2',
  }).toString();
  await page.goto(url.href);
  await page
    .locator(".checkRow")
    .filter({ hasText: "small" })
    .getByText("Replay")
    .click();
  await page
    .getByText("45 possible assignments to variables and queues")
    .waitFor();
  const stale = page.getByText("Changed since read · x, y");
  await page.click("#next");
  assert.equal(await stale.count(), 0);
  await page.click("#next");
  await stale.waitFor();
  await page.click("#next");
  await stale.waitFor({ state: "hidden" });
  await page.click("#prev");
  await stale.waitFor();

  url.hash = new URLSearchParams({
    source: `type Msg = Ping | Pong
channel net: Msg max 1
var x: 0..2 = 0
actor Sender:
    process:
        if x == 0:
            x = 1
        else:
            x = 0
        send Ping on net
actor Receiver:
    on Ping from net:
        x = 2`,
  }).toString();
  await page.goto(url.href);
  await table.click();
  const edit = (name: string) =>
    page.locator(".actionTable").getByRole("button", { name });
  await edit("Receiver › on Ping from net").waitFor();
  await edit("Sender › process › if x == 0").click();
  await page.getByRole("button", { name: "Add statement" }).click();
  const last = page.locator("#actionBody textarea").last();
  assert.equal(await last.inputValue(), "            ");
  await last.pressSequentially("x = 2");
  await page.getByRole("button", { name: "Apply and check" }).click();
  await table.click();
  await edit("Sender › process › else").click();
  assert.equal(
    await page.locator("#actionBody textarea").inputValue(),
    "            x = 0",
  );
  await page.click("#close");
  await table.click();
  await edit("Sender › process › if x == 0").click();
  assert.equal(await last.inputValue(), "            x = 2");
  await page.click("#close");
}
