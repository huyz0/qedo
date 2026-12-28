import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import type { Browser } from "playwright-core";
import type { Answer, Note } from "./tla-files.ts";

declare global {
  interface Window {
    /** What the test answers in place of the importer. */
    importer?: (names: string[]) => Answer | "crash" | "wait";
    requests: unknown[];
    /** Workers that import and still run. */
    importing: number;
    late?: () => void;
  }
}

const bank = "---- MODULE Bank ----\nVARIABLE x\n====\n";
const config = "INIT Init\nNEXT Next\n";
const model = 'model "Bank"\nvar x: 0..1 = 0\naction Up:\n    x = 1 - x\n';

export async function testTla(browser: Browser) {
  const html = await readFile(
    new URL("./dist/index.html", import.meta.url),
    "utf8",
  );
  const origin = "http://localhost/studio-tla";
  const context = await browser.newContext({
    viewport: { width: 1440, height: 900 },
  });
  const page = await context.newPage();
  const failures: Error[] = [];
  page.on("pageerror", (e) => failures.push(e));
  page.setDefaultTimeout(10_000);
  const start = async (on: boolean) => {
    const body = on ? html.replace("<html ", "<html data-tla ") : html;
    await page.route(
      origin,
      (route) => route.fulfill({ body, contentType: "text/html" }),
      { times: 1 },
    );
    await page.goto(origin);
    await page.waitForSelector(".node", { state: "attached" });
  };
  await page.addInitScript(() => {
    window.requests = [];
    window.importing = 0;
    const namesIn = (request: unknown) =>
      typeof request === "object" &&
      request &&
      "names" in request &&
      Array.isArray(request.names)
        ? request.names.map(String)
        : [];
    window.Worker = class extends Worker {
      #imports = false;
      override postMessage(message: unknown) {
        if (typeof message !== "object" || !message || !("tla" in message)) {
          super.postMessage(message);
          return;
        }
        window.requests.push(message.tla);
        window.importing++;
        this.#imports = true;
        const names = namesIn(message.tla);
        const answer = window.importer?.(names);
        const reply = (tla: Answer) =>
          this.dispatchEvent(
            new MessageEvent("message", { data: { tla: JSON.stringify(tla) } }),
          );
        if (answer === undefined) super.postMessage(message);
        else if (answer === "crash") this.dispatchEvent(new Event("error"));
        else if (answer === "wait")
          window.late = () => reply({ qedo: "late", notes: [] });
        else setTimeout(() => reply(answer));
      }
      override terminate() {
        if (this.#imports) window.importing--;
        this.#imports = false;
        super.terminate();
      }
    };
  });
  const drop = (files: Record<string, string | number[]>) =>
    page.evaluate((all) => {
      const dataTransfer = new DataTransfer();
      for (const [name, content] of Object.entries(all))
        dataTransfer.items.add(
          new File(
            [typeof content === "string" ? content : new Uint8Array(content)],
            name,
          ),
        );
      for (const kind of ["dragover", "drop"])
        document.body.dispatchEvent(
          new DragEvent(kind, { dataTransfer, bubbles: true }),
        );
    }, files);
  const status = page.locator("#tlaStatus");
  const says = (text: string) => status.getByText(text).waitFor();
  const answers = (answer: Answer | "crash" | "wait") =>
    page.evaluate((a) => {
      window.importer = () => a;
    }, answer);
  const requests = () => page.evaluate(() => window.requests);
  const closed = () => page.waitForSelector("#tla", { state: "hidden" });
  const note = (more: Partial<Note>): Note => ({
    file: "Bank.tla",
    from: 0,
    to: 0,
    line: 1,
    column: 1,
    severity: "error",
    message: "no",
    help: null,
    ...more,
  });

  const commit = "0123456789abcdef0123456789abcdef01234567";
  const texts: Record<string, string> = {
    "specs/Bank.tla": bank,
    "specs/MC.tla": "---- MODULE MC ----\nEXTENDS Bank\n====",
    "specs/MC2.cfg": config,
    "specs/any.cfg": config,
    "other/Lone.tla": bank,
  };
  let reads: string[] = [];
  /** Opens models of a repository, with answers in place of GitHub. */
  async function repositories() {
    const cors = { "access-control-allow-origin": "*" };
    await page.route("https://api.github.com/**", (route) =>
      route.fulfill({
        headers: cors,
        body: route.request().url().includes("/commits/")
          ? commit
          : JSON.stringify({
              truncated: false,
              tree: Object.keys(texts).map((path) => ({
                path,
                mode: "100644",
                type: "blob",
                size: 9,
              })),
            }),
      }),
    );
    await page.route("https://raw.githubusercontent.com/**", (route) => {
      const path =
        route
          .request()
          .url()
          .split(commit + "/")[1] ?? "";
      reads.push(path);
      const text = texts[path];
      return text === "gone"
        ? route.abort()
        : route.fulfill({ headers: cors, body: text ?? "" });
    });
    const follow = (model: string) =>
      page.evaluate((path) => {
        location.hash = "";
        location.hash =
          "#repo=a/b" + (path && "&model=" + encodeURIComponent(path));
      }, model);

    // The importer asks for a module, which Studio finds beside the others.
    await page.evaluate((source) => {
      const error = {
        file: "MC.tla",
        from: 0,
        to: 0,
        line: 1,
        column: 1,
        severity: "error",
        message: "a module is missing",
      };
      window.importer = (names) =>
        names.includes("Bank.tla")
          ? { qedo: source.replace("Bank", "MC"), notes: [] }
          : { error, missing: ["Bank"] };
    }, model);
    await follow("");
    await page.locator("#repoStatus").getByText("2 models in a/b").waitFor();
    assert.equal(await page.locator("#repoList button").count(), 2);
    await page.locator("#repoList button").getByText("MC2.cfg").click();
    await page.locator("#filename").getByText("MC.qed").waitFor();
    await closed();
    assert.deepEqual(reads, [
      "specs/MC2.cfg",
      "specs/MC.tla",
      "specs/Bank.tla",
    ]);
    assert.equal(await page.innerText("#fileStatus"), "From GitHub");
    assert.match(
      (await page.getAttribute("#fileStatus", "title")) ?? "",
      /specs\/MC2\.cfg/,
    );
    // A name that says nothing brings all modules of the folder.
    await follow("specs/any.cfg");
    await says("The model is ready.");
    assert.equal(await page.inputValue("#tlaModule"), "MC");
    assert.equal(await page.locator("#tlaModule option").count(), 2);
    await page.keyboard.press("Escape");
    // The address of a module works if a .cfg is for it.
    const imports = (await requests()).length;
    await follow("specs/MC.tla");
    await page.waitForFunction((n) => window.requests.length > n + 1, imports);
    await closed();
    assert.partialDeepStrictEqual((await requests()).at(-1), {
      root: "MC",
      names: ["MC.tla", "MC2.cfg", "Bank.tla"],
    });
    // Another place with the same model has a draft and a link of its own.
    await page.evaluate(() => {
      location.hash = "#repo=c/d&model=specs%2FMC2.cfg";
    });
    await page.locator("#filename").getByText("MC (3).qed").waitFor();
    assert.match(
      (await page.getAttribute("#fileStatus", "title")) ?? "",
      /^c\/d at/,
    );
    await follow("other/Lone.tla");
    await page.locator("#repoList").getByText("No model matches.").waitFor();
    await page.keyboard.press("Escape");

    // What the repository does not have, or does not give, is named.
    reads = [];
    texts["specs/Bank.tla"] = "gone";
    await follow("specs/MC2.cfg");
    await says("Add Bank.tla.");
    await page
      .locator("#tlaNotes")
      .getByText("Bank.tla: Cannot reach GitHub.", { exact: false })
      .waitFor();
    assert.equal(reads.filter((r) => r === "specs/Bank.tla").length, 1);
    await page.screenshot({ path: "dist/tla-missing.png" });
    await page.keyboard.press("Escape");
    delete texts["specs/Bank.tla"];
    await follow("specs/MC2.cfg");
    await says("Add Bank.tla.");
    assert.equal(await page.locator("#tlaNotes p").count(), 0);
    // It can come from the reader's computer.
    await drop({ "Bank.tla": bank });
    await says("The model is ready.");
    // Then the model is not that of the repository.
    await page.click("#tlaOpen");
    await closed();
    assert.equal(await page.innerText("#fileStatus"), "In memory");
  }

  // Nothing shows while it is off.
  await start(false);
  assert.equal(await page.getAttribute("#localInput", "accept"), ".qed");
  assert.equal(
    await page.getAttribute("#openFile", "title"),
    "Open local .qed files (Ctrl O)",
  );
  assert.equal(await page.textContent("#dropFiles b"), "Open .qed files");
  await drop({ "Bank.tla": bank, "Bank.cfg": config });
  await page.getByText("Skipped 2 file(s). Choose UTF-8 .qed files.").waitFor();
  assert.equal(await page.locator("#tla").count(), 0);

  await start(true);
  assert.equal(
    await page.getAttribute("#localInput", "accept"),
    ".qed,.tla,.cfg",
  );
  // The importer itself finds a mistake, at its place in a text with line ends
  // of Windows and signs that take two units.
  const broken =
    "\uFEFF---- MODULE Bank ----\r\n\\* 😀 text\r\ny == 1\r\nx == (* 😀 *) )\r\n====\r\n";
  await drop({ "Bank.TLA": broken, "Bank.cfg": config });
  await says("Studio cannot import this model.");
  const row = page.locator("#tlaNotes button");
  assert.match(await row.innerText(), /^Bank\.tla, line 4/);
  assert.equal(await page.innerText("#tlaSource .found mark"), ")");
  assert.equal(await page.locator("#tlaOpen").isDisabled(), true);
  // Enter must not close the dialog.
  assert.equal(await page.evaluate(() => document.activeElement?.id), "tlaAdd");
  await page.screenshot({ path: "dist/tla-error.png" });

  // A new version of the file replaces the old one. The choice is certain, so
  // the model opens by itself.
  await answers({ qedo: model, notes: [] });
  await drop({ "Bank.tla": bank });
  await closed();
  assert.equal(await page.innerText("#filename"), "Bank.qed");
  assert.match(await page.innerText(".cm-content"), /action Up/);
  await page.locator("#status").getByText("All passed").waitFor();
  assert.deepEqual((await requests()).at(-1), {
    root: "Bank",
    config: "Bank.cfg",
    names: ["Bank.tla", "Bank.cfg"],
    texts: [bank, config],
  });
  // The same files show the same draft.
  await drop({ "Bank.tla": bank, "Bank.cfg": config, "side.txt": "" });
  await closed();
  await page
    .getByText("Skipped 1 file(s).")
    .getByText("Imported Bank.tla with Bank.cfg.")
    .waitFor();
  assert.equal(await page.innerText("#filename"), "Bank.qed");

  // One file is not enough. Ctrl+O and the button add the other one, and .qed
  // files among them open behind the dialog.
  await page.evaluate(() => {
    Object.defineProperty(window, "showOpenFilePicker", { value: undefined });
  });
  const count = (await requests()).length;
  await drop({ "Bank.cfg": config });
  await says("Add the .tla file of the model.");
  const file = (name: string, text: string) => ({
    name,
    mimeType: "text/plain",
    buffer: Buffer.from(text),
  });
  let chooser = page.waitForEvent("filechooser");
  await page.keyboard.press("Control+o");
  await (await chooser).setFiles([file("side.qed", model)]);
  await page.locator("#files").getByText("side.qed").waitFor();
  await says("Add the .tla file of the model.");
  await page.keyboard.press("Escape");
  await closed();
  await drop({ "Bank.tla": bank });
  await says("Add the .cfg file.");
  assert.equal((await requests()).length, count);
  chooser = page.waitForEvent("filechooser");
  await page.click("#tlaAdd");
  await (await chooser).setFiles([file("Bank.cfg", config)]);
  await closed();

  // The dialog stays while the reader chooses more files.
  await answers("wait");
  for (const more of ["key", "button"]) {
    await drop({ "Bank.tla": bank, "Bank.cfg": config });
    await says("Importing…");
    chooser = page.waitForEvent("filechooser");
    if (more === "key") await page.keyboard.press("Control+o");
    else await page.click("#tlaAdd");
    await chooser;
    await page.evaluate(() => window.late?.());
    await says("The model is ready.");
    await page.keyboard.press("Escape");
    await closed();
  }

  // Several .cfg files: the reader chooses, and the module follows.
  await answers({
    qedo: model,
    notes: [
      note({
        severity: "warning",
        message: "SYMMETRY is left out",
        help: "The check takes longer.",
        file: "MC2.cfg",
        from: 5,
        to: 9,
      }),
      note({ severity: "warning", message: "about all of it" }),
    ],
  });
  await drop({
    "Bank.tla": bank,
    "Bank.cfg": config,
    "MC.tla": "---- MODULE MC ----\nEXTENDS Bank\n====",
    "MC2.cfg": config,
  });
  await says("The model is ready. Read these notes first.");
  assert.equal(await page.inputValue("#tlaModule"), "Bank");
  await page.selectOption("#tlaModule", "MC");
  assert.equal(await page.inputValue("#tlaConfig"), "MC2.cfg");
  await page.selectOption("#tlaModule", "Bank");
  assert.equal(await page.inputValue("#tlaConfig"), "Bank.cfg");
  await page.selectOption("#tlaConfig", "MC2.cfg");
  assert.equal(await page.inputValue("#tlaModule"), "MC");
  await page.locator("#tlaOpen:enabled").waitFor();
  assert.partialDeepStrictEqual((await requests()).at(-1), {
    root: "MC",
    config: "MC2.cfg",
  });
  assert.equal(await page.innerText("#tlaSource mark"), "Init");
  assert.equal(await row.nth(1).isDisabled(), true);
  assert.equal(await row.nth(1).innerText(), "Bank.tla\nabout all of it");
  await page.screenshot({ path: "dist/tla-notes.png" });
  // A new version of a file keeps the choice. The keys go on in the list.
  await page.focus("#tlaConfig");
  await drop({ "MC2.cfg": config, "side.txt": "" });
  await page.locator("#tlaOpen:enabled").waitFor();
  await page.screenshot({ path: "dist/tla-skipped.png" });
  await page
    .locator("#toast:popover-open")
    .getByText("Skipped 1 file(s).")
    .waitFor();
  assert.equal(await page.inputValue("#tlaConfig"), "MC2.cfg");
  assert.equal(
    await page.evaluate(() => document.activeElement?.id),
    "tlaConfig",
  );
  await page.selectOption("#tlaModule", "Bank");
  await page.locator("#tlaOpen:enabled").waitFor();
  assert.equal(await page.inputValue("#tlaConfig"), "MC2.cfg");
  await page.click("#tlaOpen");
  await closed();

  // The focus does not get lost when a ready model is followed by a mistake.
  const answersNote = [note({ severity: "warning" })];
  await answers({ qedo: model, notes: answersNote });
  await drop({ "Bank.tla": bank, "Bank.cfg": config });
  await says("The model is ready. Read this note first.");
  const focused = () => page.evaluate(() => document.activeElement?.id);
  assert.equal(await focused(), "tlaOpen");
  await answers({ error: note({ to: 4 }), missing: [] });
  await drop({ "Bank.tla": bank });
  await says("Studio cannot import this model.");
  assert.equal(await focused(), "tlaAdd");
  // A file that went away since it was chosen has its own message.
  await page.evaluate(async () => {
    const file = new File([""], "Bank.tla");
    file.arrayBuffer = () =>
      Promise.reject(new DOMException("", "NotReadableError"));
    const folder = await navigator.storage.getDirectory();
    const moved = await folder.getFileHandle("Bank.tla", { create: true });
    moved.getFile = () => Promise.resolve(file);
    const gone = await folder.getFileHandle("Gone.CFG", { create: true });
    gone.getFile = () => Promise.reject(new DOMException("", "NotFoundError"));
    window.showOpenFilePicker = () => Promise.resolve([moved, gone]);
  });
  await page.click("#tlaAdd");
  await says("Studio cannot read Bank.tla.");
  for (const name of ["Bank.tla", "Gone.cfg"])
    await page
      .getByText(name + ": the browser cannot read this file. Choose it again")
      .waitFor();
  await page.evaluate(() => {
    delete window.showOpenFilePicker;
  });
  await page.keyboard.press("Escape");
  await closed();

  // What is missing is named, and so is a file that cannot be read.
  await answers({ error: note({ to: 4 }), missing: ["Other", "More"] });
  await drop({ "Bank.tla": bank, "Bank.cfg": config, "Old.tla": [0xe9, 65] });
  await says("Add Other.tla, More.tla.");
  await page
    .getByText("Old.tla: this is not a UTF-8 text file", { exact: true })
    .waitFor();
  // A model does not open by itself then.
  await answers({ qedo: model, notes: [] });
  await drop({ "Other.tla": "", "More.tla": "" });
  await says("The model is ready.");
  // One that is chosen stays so until it can be read.
  await drop({ "Bank.cfg": [0xe9, 65], "MC.cfg": config });
  await says("Studio cannot read Bank.cfg.");
  assert.equal(await page.locator("#tlaOpen").isDisabled(), true);
  await drop({ "Bank.cfg": config });
  await says("The model is ready.");
  assert.equal(await page.inputValue("#tlaConfig"), "Bank.cfg");
  assert.partialDeepStrictEqual((await requests()).at(-1), {
    names: ["Bank.tla", "Bank.cfg", "Other.tla", "More.tla", "MC.cfg"],
  });
  await answers("crash");
  await drop({ "Bank.tla": bank });
  await says("The import stopped unexpectedly.");
  assert.equal(await page.evaluate(() => window.importing), 0);

  // An answer that comes after the dialog was closed, or replaced by another
  // one, changes nothing.
  for (const leave of ["Escape", "link"]) {
    await answers("wait");
    await drop({ "Bank.tla": bank, "Bank.cfg": config });
    await says("Importing…");
    assert.equal(await page.evaluate(() => window.importing), 1);
    if (leave === "Escape") await page.keyboard.press("Escape");
    else
      await page.evaluate(() => {
        location.hash = "#repo=bitbucket.org%2Fa%2Fb";
      });
    await page.waitForFunction(() => window.importing === 0);
    await page.evaluate(() => window.late?.());
    assert.equal(await page.isVisible("#repo"), leave === "link");
    assert.doesNotMatch(await page.innerText(".cm-content"), /late/);
    if (leave === "Escape") continue;
    // Files that arrive while another dialog is open take its place.
    await page.evaluate(() => {
      const input = document.querySelector("#localInput");
      if (!(input instanceof HTMLInputElement)) throw Error("No input");
      const data = new DataTransfer();
      data.items.add(new File(["x"], "Late.tla"));
      input.files = data.files;
      input.dispatchEvent(new Event("change"));
    });
    await says("Add the .cfg file.");
  }
  // The mark is in view, also far to the right.
  await answers({
    error: note({ file: "Late.tla", from: 900, to: 905 }),
    missing: [],
  });
  await drop({ "Late.tla": "a ".repeat(500), "Late.cfg": config });
  await page.waitForSelector("#tlaSource mark");
  assert.ok(
    await page.locator("#tlaSource").evaluate((view) => {
      const mark = view.querySelector("mark")?.getBoundingClientRect();
      const { left, right } = view.getBoundingClientRect();
      return mark && mark.left >= left && mark.right <= right;
    }),
  );
  await page.keyboard.press("Escape");
  await closed();
  await repositories();
  // On a phone nothing is wider than the page.
  await page.setViewportSize({ width: 360, height: 700 });
  await page.evaluate(() => {
    delete window.importer;
  });
  await drop({ "Bank.tla": broken, "Bank.cfg": config });
  await page.waitForSelector("#tlaSource mark");
  assert.ok(
    await page.locator("dialog").evaluate((d) => d.scrollWidth <= innerWidth),
  );
  await page.screenshot({ path: "dist/tla-phone.png" });
  assert.deepEqual(failures, []);
  await context.close();
}
