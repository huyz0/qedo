---
slug: /command-line
---

# Command line

The `qedo` command checks models, proves them and compares them with real code. You will need only two or three of its commands most of the time.

New to Qedo? The lesson [Check and prove](learn/prove.mdx) shows the two main commands with a jar of cookies.

## Install

You need [Rust](https://rustup.rs):

```sh
cargo install --git https://github.com/huyz0/qedo qedo-checker
qedo --version
```

`qedo induct` and `qedo prove` also use [Z3](https://github.com/Z3Prover/z3), a program that solves logic problems. You don’t have to install it. The first proof downloads the version that Qedo is tested with, 20 to 50 MB from Z3’s own releases, checks that it is the right file, and keeps it for later.

- If the `z3` on your `PATH` has that same version, Qedo uses it and downloads nothing.
- To choose another Z3, set `QEDO_Z3` to its path. `QEDO_Z3=z3` means the one on your `PATH`. Then Qedo never downloads one. An older Z3 may miss a proof or an example.
- Without a connection, Qedo uses the `z3` on your `PATH`, whatever its version, and says so.
- Downloads are in the folder `qedo` of your user’s cache, such as `~/.cache/qedo`. `QEDO_CACHE` names another folder.
- On Linux with an ARM processor, the download needs a recent system, such as Ubuntu 24.04. On an older one, install Z3 yourself.

## Which command do I need?

| I want to…                                          | Use                                                     |
| --------------------------------------------------- | ------------------------------------------------------- |
| find bugs in a model                                | [`qedo check`](#find-bugs-qedo-check)                   |
| be sure for any number of workers, files or cookies | [`qedo induct`](#prove-every-size-qedo-induct)          |
| see whether my program follows the model            | [`qedo verify` and `qedo tests`](#check-real-code)      |
| prove that a method in my code follows the model    | [`qedo prove`](#check-real-code)                        |
| start from something that exists                    | [`qedo patterns` and `qedo library`](#ready-made-parts) |

## Format a model

Use `qedo fmt cookie-jar.qed` to preview a formatted copy. It keeps comments and line breaks and uses four spaces per block. To save the result in the original file, run `qedo fmt --write cookie-jar.qed`. If the syntax is invalid, the command reports the error and leaves the file unchanged.

Run `qedo fmt --check a.qed b.qed` to check one or more files without writing them. It lists the files that need formatting on standard error. Exit code 0 means all files are formatted, 1 means formatting differs and 2 means the command or a file has an error.

## Find bugs: `qedo check`

```sh
qedo check cookie-jar.qed
```

It tries everything that can happen, at the sizes that the model names. For each rule it prints `✓`, or `✗` with the steps that break the rule. The model can do exactly what these steps say.

Give it several files to check them one after another. These options help when a check needs something else:

| When                           | Add                      | What it does                                                                           |
| ------------------------------ | ------------------------ | -------------------------------------------------------------------------------------- |
| it takes too long              | `--time-limit 10m`       | Stops looking for more after that time and reports what it found. Use `s`, `m` or `h`. |
| steps rarely affect each other | `--skip-orders`          | Does not try orders that make no difference.                                           |
| it runs out of memory          | `--disk states/`         | Keeps its work in a folder on the disk. Not on Windows.                                |
| the model is far too big       | `--simulate --runs 1000` | Follows random runs. This can find bugs, but it proves nothing.                        |
| the rules changed too          | `--rules-of old.qed`     | Checks [the rules of the older version](checking.md#rules-of).                         |
| a script reads the result      | `--json`                 | Prints JSON, for one file at a time.                                                   |

If a check is slow, first make the model smaller. Two or three workers are often enough to show a bug. [Checking models](checking.md) lists every option, explains the results and helps with common mistakes.

## Prove every size: `qedo induct`

```sh
qedo induct any-jar.qed
```

`check` covers the sizes that you name. `induct` looks for a proof that covers all of them. Name the sizes to vary in the `check:` block of the model, as in `Size in 1..4`; the proof then holds for every `Size`, not only for those four.

`induct` proves the rules of a model. To prove that a method in your code follows the model, use [`qedo prove`](#check-real-code).

Run `qedo check` first. Then read the answer of `induct` like this:

| It says       | It means                                                                                      | What to do                                                                   |
| ------------- | --------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------- |
| `PROVED`      | True for every size.                                                                          | Nothing. You are done with this rule.                                        |
| `NOT PROVED`  | It found a step that breaks the rule, from a state that may never occur.                      | If `check` passes, add a rule that says why that state cannot occur.         |
| `BROKEN`      | False from the start, or in a run that `--suggest` or `--try` saw.                            | Fix the model or the rule.                                                   |
| `UNKNOWN`     | No answer.                                                                                    | Give it more time with `--timeout-ms`, or larger examples with `--max-size`. |
| `not covered` | This kind of rule cannot be proved this way, for example one with `possible` or `eventually`. | Rely on `check`.                                                             |

The answer ends with a summary: what was checked, which rules it is not sure about, and which command to try next. “Not sure” does not mean that a rule is wrong.

[Proofs for every size](generated/induction.md) explains how it works and what it covers.

**A rule that is true but not proved** often needs another rule that says why some state cannot occur. `induct` can look for it:

```sh
qedo induct --suggest any-jar.qed
```

This can take up to 10 minutes. It prints the rules that it found and proved, ready to copy into your model. If it runs out of time or finds nothing, that says nothing against your rule. [Helper rules](generated/induction.md#helper-rules) has the details.

You or your AI assistant may have an idea for such a rule. `--try` tests it without a change to the file:

```sh
qedo induct --try 'expect "no cookie goes missing": always jar + ana + ben == Size' any-jar.qed
```

If a run of the model breaks the rule, `induct` shows the run and leaves the rule out. The others have to be proved like the rules of the model. Give `--try` once for each rule. Copy the ones that are `PROVED` into the model.

**Large numbers,** such as amounts of money, can be too much for `check`. Then try this:

```sh
qedo induct --steps 8 bank.qed
```

It is not a proof. It looks for a run of at most 8 steps that breaks a rule, without visiting the states one by one. [Runs that break a rule](generated/induction.md#runs-that-break-a-rule) has the details. It leaves out some rules, such as those with `possible`, `eventually` or `was`, and prints `not covered` beside each of them. It doesn’t look for deadlocks or errors in steps either.

Its exit codes differ from those below: 1 means that it found such a run, 3 that no run with so few steps breaks a rule that it covers, and 2 that it could not decide or that there is a mistake.

## Check real code

Each command links to the page that explains it.

| Command                                                               | What it does                                                                                  | For example                                              |
| --------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- | -------------------------------------------------------- |
| [`qedo verify`](connect/logs.mdx)                                     | Reads a log of what your program did, and checks that the model allows it.                    | `qedo verify jar.qed party.log`                          |
| [`qedo tests`](connect/generate-tests.mdx)                            | Writes test cases from the model, and can run them on your code in the same command.          | `qedo tests --negative jar.qed -o tests.json`            |
| [`qedo prove`](connect/prove.mdx)                                     | Proves that a method does what an action says.                                                | `qedo prove jar.qed --lower --action Kid.take`           |
| [`qedo service`](generated/attached-models.md#external-http-services) | Sends test requests to an HTTP service. It resets the data there, so use only a test service. | `qedo service bank.qed --base-url http://localhost:8080` |

These commands help you connect a model to code:

| Command                                                                                                    | What it does                                                                                                 | For example                                                                                      |
| ---------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------ |
| [`qedo attach`](generated/attached-models.md)                                                              | Writes a file that says which method belongs to which action, for a model without annotations.               | `qedo attach jar.qed --to jar.go -o jar.attach.yaml`                                             |
| [`qedo bind`](connect/bind.mdx)                                                                            | Writes the adapter that runs generated tests against your code.                                              | `qedo bind jar.qed -o binding_test.go`                                                           |
| [`qedo instrument`](generated/attached-models.md#runtime-instrumentation)                                  | Adds the log lines that `verify` reads.                                                                      | `qedo instrument bank.qed --impl Bank --action Teller.transfer --actor-id teller -o Staged.java` |
| [`qedo extract`](generated/implementation-bindings.md#using-a-contract)                                    | Prints the model that is written in the comments of a source file.                                           | `qedo extract src -o bank.qed`                                                                   |
| [`qedo models`](generated/implementation-bindings.md#phase-18--model-discovery-and-filtering)              | Lists the models in a file or folder.                                                                        | `qedo models src`                                                                                |
| [`qedo locations`](generated/native-annotations.md#finding-local-sources)                                  | Lists the source files that a model names.                                                                   | `qedo locations jar.qed`                                                                         |
| [`qedo bindings --resolve`](generated/native-annotations.md#inspecting-local-bindings)                     | Shows which method each action is connected to.                                                              | `qedo bindings jar.qed --resolve`                                                                |
| [`qedo links`](generated/native-annotations.md#links-for-other-tools)                                      | Says for each model of a folder which code belongs to it, as JSON for other tools.                           | `qedo links src`                                                                                 |
| [`qedo resolve`](generated/implementation-bindings.md#phase-10--compiler-backed-implementation-resolution) | Asks the compiler of the project which method an action belongs to, for a model in the comments of the code. | `qedo resolve src --impl Bank --action Teller.transfer`                                          |
| [`qedo schedules`](generated/implementation-bindings.md#generating-and-running-schedules)                  | Lists orders in which a test can run two or more calls.                                                      | `qedo schedules jar.qed --action Kid.take`                                                       |

## Ready-made parts

| Command                                  | What it does                                                                     |
| ---------------------------------------- | -------------------------------------------------------------------------------- |
| [`qedo patterns`](generated/patterns.md) | Lists models of common designs, such as a lock. `qedo patterns lock` prints one. |
| [`qedo library`](generated/library.md)   | Lists definitions to use in your model. `qedo library graphs` prints one.        |

## Other tools

| Command                                                       | What it does                                              | For example                           |
| ------------------------------------------------------------- | --------------------------------------------------------- | ------------------------------------- |
| [`qedo export --tla`](generated/tla-export.md)                | Writes the model for TLC, the checker of TLA+.            | `qedo export --tla jar.qed --out tla` |
| [`qedo import --tla`](generated/tla-import.md)                | Writes a TLA+ model as a model for Qedo.                  | `qedo import --tla Jar.tla`           |
| [`qedo lsp`](generated/native-annotations.md#language-server) | Shows mistakes in your editor. The editor starts it.      | none: another program starts it       |
| [`qedo dap`](debug.md)                                        | Steps through a run in your editor. The editor starts it. | none: another program starts it       |
| [`qedo mcp`](ai.md#give-the-agent-tools)                      | Lets an AI agent use Qedo. The agent starts it.           | none: another program starts it       |

## Step through a model

Run `qedo repl jar.qed` to try one run by hand. To compare files, run
`qedo repl jar.qed counter.qed`. Each combination of swept constants has its
own number. The first model that can start is selected. Switching starts a
fresh run and clears the previous history. If the selection fails, the
current run stays intact. Enter a one-line Qedo
expression such as `1 + 2` or a variable name to inspect the current state.
Expressions use the debugger’s model-level scope. To inspect a step event,
define `def just_up = last step is Up` in a model with an action `Up`, then
enter `just_up` after `:step Up`.

| Command | What happens |
| --- | --- |
| `:models` | Lists files and sweep values and shows the active model. |
| `:model 2` | Starts a fresh run of model 2. |
| `:steps` | Lists the available choices and their effects. |
| `:step Add` | Runs the named action when it has one possible outcome. Use the full name for actor actions. |
| `:step 2` | Takes choice 2 from the current list, even if several choices have the same name. |
| `:state` | Shows the current state and broken state or step rules. |
| `:back` | Undoes one step. |
| `:reset` or `:reset 2` | Starts again at the first or second initial state. |
| `:help` or `:quit` | Shows commands or exits. |

You can pipe commands into the REPL. End of input closes it. An invalid
command, expression or failed step prints a diagnostic and leaves the state
unchanged. The REPL exits 0 after a session and 2 on a startup or input error.
Use `qedo check` to check whole runs and explore other choices.

## Export the state graph

Run `qedo graph --dot jar.qed > jar.dot` to draw states and steps with Graphviz.
DOT is the default. Initial states have a double circle. To make an SVG, run
`dot -Tsvg jar.dot -o jar.svg`.

Use `qedo graph --json jar.qed` for a script. The `init` array lists initial
state IDs. Each entry in `states` has an `id` and an array of Qedo display
strings in `slots` order. Each edge gives `from`, `to`, the numeric `unit`
and a readable `label`. An action that leaves the state unchanged still has
an edge. The checker’s implicit stuttering steps are omitted.

The graph follows the model's exploration settings and reductions. A sweep
uses the first combination. Simulation is unsupported. All edges are kept
in memory, so start with `--max-states 1000` for large models. A limit marks
the graph as partial and gives exit 3. A model or command error gives exit 2.
Exit 0 means graph export succeeded even if a property failed.

## Export a trace

Run `qedo export --itf jar.qed > trace.itf.json` to check one model and save
one trace in the Informal Trace Format. Qedo prefers the first counterexample,
then the first witness. To select a rule by its exact name, use
`qedo export --itf jar.qed --property "jar is empty"`.
Exit 0 means a trace was written, even for a failed rule. A missing trace,
a sweep with several combinations or a model error gives exit 2.

The `vars` list names the stored slots, including actor and process state.
Each entry in `states` gives all values. The top-level `#meta` includes the
rule, trace kind and failure. A repeating trace has a top-level `loop` field
with the zero-based index of the first state in the cycle.
Integers use `#bigint`, tuples use `#tup`, sets use `#set` and maps use `#map`.
Lists are arrays and records are objects. Enum names are strings.
Qedo represents an actor copy with an `actor` field, `none` with a `tag` of
`none`, and a variant with fields by its `tag` and positional `args`.

## Exit codes

A script can tell from the exit code how it went:

| Code | `qedo check`                                                                                    | `qedo induct`                                                           |
| ---- | ----------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| 0    | Every rule holds.                                                                               | Every rule that it covers is proved.                                    |
| 1    | A rule fails, or the model cannot start, for example because a first value is outside its type. | A rule of the model is false from the start, or in a run that was seen. |
| 2    | There is a mistake in the model or the command.                                                 | Something is not proved, or there is a mistake.                         |
| 3    | Nothing failed, but the check did not finish. Not a proof.                                      |                                                                         |

A `0` from `check` is not a proof if the result says `Incomplete`, for example with `--max-depth` or `--simulate`. Run `qedo --help` to see every command with all its options.
