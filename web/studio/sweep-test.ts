import assert from "node:assert/strict";
import type { Page } from "playwright-core";

export async function testSweep(page: Page) {
  await page.evaluate(() => {
    Object.defineProperty(navigator, "hardwareConcurrency", {
      value: 3,
      configurable: true,
    });
  });
  const url = new URL("./dist/index.html", import.meta.url);
  const source =
    'const N = 300\nvar x: 0..N = N\naction Down:\n    when x > 0\n    x -= 1\ndone when x == 0\nexpect "small": always x <= 302\ncheck:\n    N in 300..304';
  url.hash = new URLSearchParams({ source }).toString();
  await page.goto(url.href);
  await page
    .locator("#duration")
    .filter({ hasText: "3 workers" })
    .waitFor({ state: "attached" });
  const sizes = page.locator("#model");
  assert.deepEqual(await sizes.locator("option").allTextContents(), [
    "N=300",
    "N=301",
    "N=302",
    "N=303",
    "N=304",
  ]);
  assert.equal(await sizes.inputValue(), "3");
  await page.click("#inspect");
  for (const index of [4, 2, 0, 3, 1]) {
    await sizes.selectOption(String(index));
    await page
      .getByText(`${index + 301} possible assignments to variables and queues`)
      .waitFor();
    await page
      .locator("#canvas article")
      .getByText(String(index + 300), { exact: true })
      .first()
      .waitFor();
    await page.locator('#canvas [data-to="1"]').click();
    await page
      .locator("#canvas article")
      .getByText(String(index + 299), { exact: true })
      .first()
      .waitFor();
  }

  const single = `var n: 0..300 = any
var ready: bool = false
action Start:
    when not ready
    ready = true
action Down:
    when ready and n > 0
    n -= 1
done when ready and n == 0
expect "small": always not ready or n < 280`;
  url.hash = new URLSearchParams({ source: single }).toString();
  await page.goto(url.href);
  await page
    .locator("#duration")
    .filter({ hasText: "3 workers" })
    .waitFor({ state: "attached" });
  await page
    .getByText("602 possible assignments to variables and queues")
    .waitFor();
  const parallel = await page.locator("#results").innerText();
  await page
    .locator(".checkRow")
    .filter({ hasText: "small" })
    .getByText("Replay")
    .click();
  await page.click("#next");
  assert.match(await page.innerText("#controls"), /Trace 1/);

  // Refuse a secondary worker after the first has begun its partition.
  // Only a complete, serial result should reach the size picker.
  await page.evaluate(() => {
    window.Worker = class extends Worker {
      override postMessage(
        message: unknown,
        options?: Transferable[] | StructuredSerializeOptions,
      ) {
        if (
          message &&
          typeof message === "object" &&
          (("slot" in message && message.slot === 1) || "helper" in message)
        ) {
          document.body.dataset.refused = "yes";
          throw new Error("Worker quota exceeded");
        }
        if (Array.isArray(options)) super.postMessage(message, options);
        else super.postMessage(message, options);
      }
    };
  });
  await page.click("#validate");
  await page
    .locator('body[data-refused="yes"] #duration')
    .filter({ hasText: /ms$/ })
    .waitFor({ state: "attached" });
  assert.equal(await page.locator("#results").innerText(), parallel);
  await page.evaluate(() => {
    delete document.body.dataset.refused;
  });
  url.hash = new URLSearchParams({ source }).toString();
  await page.goto(url.href);
  await page
    .locator('body[data-refused="yes"] #duration')
    .filter({ hasText: /ms$/ })
    .waitFor({ state: "attached" });
  assert.equal(await sizes.locator("option").count(), 5);
  assert.equal(await sizes.inputValue(), "3");
  await page.reload();
}
