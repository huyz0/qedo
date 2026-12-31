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
  await page.getByText("Stale copy of total").waitFor();
  // Saving zero over the initial zero still has a source location.
  await page.locator("#canvas .history[data-change='2'][data-line]").click();
  assert.match(await page.innerText("#controls"), /Trace 2/);
  assert.match(
    await page.innerText("#editor .cm-linkedLine"),
    /snapshot = total/,
  );
}
