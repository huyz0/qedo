import assert from "node:assert/strict";
import type { Page } from "playwright-core";

export async function testExercises(page: Page) {
  await page.click("#exercises");
  const list = page.locator("#practiceList");
  assert.equal(await list.locator("button").count(), 5);
  await list.locator("button").first().click();
  const panel = page.locator("#exercise");
  const status = panel.getByRole("status");
  const choices = panel.locator(".patches button");
  for (const answer of [2, 1, 2, 1, 2]) {
    await status.filter({ hasText: "Check failed" }).waitFor();
    await panel.locator("summary").click();
    assert.equal(await panel.locator("details[open]").count(), 1);
    await choices.nth(3 - answer).click();
    await status.filter({ hasText: "Check failed" }).waitFor();
    await choices.nth(answer).click();
    await status.filter({ hasText: "Solved." }).waitFor();
    await panel.locator("#continueTask").click();
  }
  await list.getByText("5 of 5 solved").waitFor();
  await list.locator("button").first().click();
  await status.filter({ hasText: "Solved." }).waitFor();
  await page.locator("#editor .cm-content").click();
  await page.keyboard.press("Control+Home");
  await page.keyboard.insertText("# Custom note\n");
  await status.filter({ hasText: "Custom edits" }).waitFor();
  await panel.locator("#freshTask").click();
  await status.filter({ hasText: "Check failed" }).waitFor();
  await page
    .locator("#files .file")
    .filter({ hasText: "practice-lost-update" })
    .first()
    .locator("button")
    .first()
    .click();
  await status.filter({ hasText: "Custom edits" }).waitFor();
  await page.locator("#files .file").first().locator("button").first().click();
  await panel.waitFor({ state: "hidden" });
}
