---
slug: /ai
---

# Use Qedo with AI

An AI coding agent can write a Qedo model, run the check and explain what it found. Qedo is a good partner for one: the agent proposes a design, and the checker tries every order of steps and answers with facts.

Qedo is new, so an AI model does not know its syntax. The **Qedo skill** teaches it. A skill is a folder of instructions that an agent reads when a task needs it.

## Set it up

1. Install the `qedo` command. It needs [Rust](https://rustup.rs):

   ```sh
   cargo install --git https://github.com/huyz0/qedo qedo-checker
   ```

2. Add the skill in the folder of your project. It needs [Node.js](https://nodejs.org) 22.20 or later:

   ```sh
   npx skills add huyz0/qedo
   ```

   The [`skills` tool](https://github.com/vercel-labs/skills) works with Claude Code, Codex, Cursor, OpenCode and many others. Add `-a claude-code` or `-a codex` to choose one, and `-g` to install the skill for all your projects.

3. Commit the new files if your team should have the skill too.

Later, `npx skills update qedo` gets the newest version.

**By hand:** copy the folder [`skills/qedo`](https://github.com/huyz0/qedo/tree/main/skills/qedo) to the place where your agent looks for skills. For Codex, Cursor, GitHub Copilot, Gemini CLI and others that is `.agents/skills/qedo` in a project, or `~/.agents/skills/qedo` for all projects. For Claude Code it is `.claude/skills/qedo` or `~/.claude/skills/qedo`.

**Without skills:** give your assistant the text of [SKILL.md](https://raw.githubusercontent.com/huyz0/qedo/main/skills/qedo/SKILL.md). If it cannot run commands, paste its model into [Studio](pathname:///studio/) and give it the result.

## Give the agent tools

`qedo mcp` is a server for agents that support the [Model Context Protocol](https://modelcontextprotocol.io). The agent then checks models without a terminal, and can read about the language without the skill. The server runs on your computer. It reads the files that the agent names, and changes none.

It needs the `qedo` command from [step 1](#set-it-up), also if you have the VS Code extension. In Claude Code or Codex, one command adds it:

```sh
claude mcp add qedo -- qedo mcp   # Claude Code
codex mcp add qedo -- qedo mcp    # Codex
```

Other programs ask for a command and its arguments, often in a file like this:

```json
{
  "mcpServers": {
    "qedo": { "command": "qedo", "args": ["mcp"] }
  }
}
```

| Tool      | What it does                                                                                                                                    |
| --------- | ----------------------------------------------------------------------------------------------------------------------------------------------- |
| `check`   | Checks a model and shows a run that breaks each rule. It explores for a minute unless the agent asks for longer.                                |
| `explore` | Follows one run, step by step: the state, the rules it breaks, the steps that are possible next, and the value of any expression.               |
| `prove`   | Tries to [prove the rules for any number of actors](generated/induction.md), like `qedo induct`. The agent can pass [helper rules](generated/helper-rules.md) to try, without a change to your file. The first time, it downloads [Z3](command-line.md#install). |
| `verify`  | Compares [logs of real code](real-code.md) with a model.                                                                                        |
| `guide`   | Gives pages about the language, with examples and patterns.                                                                                     |

The first line of a check says `HOLDS`, `FAILS` or `NOT DECIDED`, so that an unfinished check is not taken for a pass.

`prove` can take long the first time, because it downloads Z3. Your agent may stop waiting before that is done. On a slow connection, run `qedo induct` once in a terminal first.

Some agents wait only a minute for an answer, and a check of a large model can take that long. Codex is one: add `tool_timeout_sec = 300` under `[mcp_servers.qedo]` in `~/.codex/config.toml`. With another agent, look for a similar setting, or ask it for a shorter time limit.

## What to ask

The agent uses the skill when you mention Qedo. You can also name the skill yourself: type `/qedo` in Claude Code or `$qedo` in Codex. For example:

- "Model our checkout with Qedo. Two requests can arrive at the same time. Can a customer be charged twice?"
- "Read `src/lock.go` and write a Qedo model of it. Check that two workers never hold the lock."
- "`qedo check` fails on `orders.qed`. Explain the run step by step and suggest a fix to the design."
- "Prove the rules of `lock.qed` for any number of workers. Find the helper rules that the proof needs, and add only those that are proved."
- "Generate tests from `bank.qed` and connect them to our Java service."

## What the agent does

1. It writes a small model: the state, the steps and the rules.
2. It runs `qedo check`. If the model has a mistake, the message names the line and often says how to fix it.
3. If a rule fails, it reads the run that breaks the rule and changes the design or the model.
4. It repeats this until every rule holds, then can [check your real code](real-code.md) against the model.

The exit code tells it what happened: 0 when every rule holds, 1 when one fails, 2 for a mistake in the model, and 3 when the check ran out of states or time, or did not find a `possible` goal in the part that it explored. A result that says `Incomplete` is not a proof, even if the code is 0. That happens with a depth limit or random runs, for example. `qedo check --json` gives the same result as data. [Checking models](checking.md) describes both.

## What to check yourself

The checker makes sure that the model follows its rules. It cannot know whether they are the rules you need. Before you trust a result:

- **Read the rules.** They are the `expect` lines, and they are short. Ask what is missing.
- **Look for a goal that can be reached.** A model where nothing happens breaks no rule. A `possible` rule shows that the useful case happens.
- **Watch for a weaker rule.** If a check failed and now passes, see whether the agent changed the design or only the rule.
- **Compare the model with the code.** A correct model of the wrong system proves nothing. [Logs and generated tests](real-code.md) find the differences.

## What the skill contains

| Part                                                                     | For                                                                                                                                                                                                                                                                                           |
| ------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [SKILL.md](https://github.com/huyz0/qedo/blob/main/skills/qedo/SKILL.md) | How to work, the core syntax, and the mistakes that agents often make                                                                                                                                                                                                                         |
| Reference pages                                                          | Short versions of the pages about the [language](language.md), the [rules](properties.md), the [messages](messaging.md), [checking](checking.md), [drawings](views.md) and [real code](real-code.md), and one about [helper rules](generated/helper-rules.md) |
| Examples                                                                 | Six complete models to copy from. One fails on purpose, to show how to read a run.                                                                                                                                                                                                            |

The agent reads `SKILL.md` first and opens the other files only when it needs them. The example models are checked with every change to Qedo.
