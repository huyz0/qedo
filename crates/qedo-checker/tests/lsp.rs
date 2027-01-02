use serde_json::{json, Value};
use std::{
    fs,
    io::{BufRead, Read, Write},
    process::{Command, Stdio},
};
use url::Url;

fn session(init: Value, messages: Vec<Value>) -> Vec<Value> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_qedo"))
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let start = [
        json!({"id":0,"method":"initialize","params":init}),
        json!({"method":"initialized","params":{}}),
    ];
    let stop = [
        json!({"id":99,"method":"shutdown"}),
        json!({"method":"exit"}),
    ];
    for mut msg in start.into_iter().chain(messages).chain(stop) {
        msg["jsonrpc"] = json!("2.0");
        let body = msg.to_string();
        write!(input, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
    }
    drop(input);
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let mut bytes = out.stdout.as_slice();
    let mut replies = Vec::<Value>::new();
    while !bytes.is_empty() {
        let mut line = String::new();
        bytes.read_line(&mut line).unwrap();
        let n = line
            .trim()
            .strip_prefix("Content-Length: ")
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert_eq!(bytes.read_line(&mut line).unwrap(), 2);
        let mut buf = vec![0; n];
        bytes.read_exact(&mut buf).unwrap();
        replies.push(serde_json::from_slice(&buf).unwrap());
    }
    assert_eq!(replies.pop().unwrap()["id"], 99);
    let capabilities = replies.remove(0)["result"]["capabilities"].clone();
    assert_eq!(capabilities["definitionProvider"], true);
    assert_eq!(capabilities["renameProvider"]["prepareProvider"], true);
    assert_eq!(capabilities["hoverProvider"], true);
    assert_eq!(capabilities["documentFormattingProvider"], true);
    assert_eq!(capabilities["textDocumentSync"]["change"], 1);
    assert_eq!(
        capabilities["semanticTokensProvider"]["legend"]["tokenTypes"][0],
        "decorator"
    );
    replies
}
fn open(uri: &str, text: &str) -> Value {
    json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"text":text,"version":1,"languageId":"qedo"}}})
}
fn request(uri: &str, id: i32, kind: &str, line: usize, col: usize) -> Value {
    json!({"method":format!("textDocument/{kind}"),"id":id,"params":{"textDocument":{"uri":uri},"position":{"line":line,"character":col}}})
}
#[test]
fn editing() {
    let uri = "untitled:demo";
    let other = "untitled:second";
    let replies = session(
        json!({}),
        vec![
            open(uri, "model \"😀\"\r\n@bi"),
            request(uri, 1, "completion", 1, 3),
            open(other, "@1\nmodel \"😀\""),
            request(other, 2, "semanticTokens/full", 0, 0),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"@ignore\nvar a: 0..1 = 0"}]}}),
            request(uri, 3, "semanticTokens/full", 0, 0),
            request(uri, 4, "completion", 0, 42),
            open("untitled:third", "expect \"😀\": always missing"),
            json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":uri}}}),
            request(uri, 5, "completion", 0, 1),
            request(other, 6, "completion", 0, 1),
        ],
    );
    assert_eq!(replies.len(), 11);
    assert_eq!(replies[0]["method"], "textDocument/publishDiagnostics");
    assert_eq!(replies[0]["params"]["diagnostics"][0]["severity"], 1);
    assert_eq!(replies[1]["result"], json!([{"label":"bind","kind":14}]));
    assert_eq!(
        replies[3]["result"]["data"],
        json!([0, 0, 1, 0, 0, 0, 1, 1, 3, 0, 1, 0, 5, 1, 0, 0, 6, 4, 2, 0])
    );
    assert_eq!(replies[4]["params"]["diagnostics"], json!([]));
    assert_eq!(replies[5]["result"]["data"][2], 7);
    assert_eq!(replies[6]["result"], json!([]));
    assert_eq!(
        replies[7]["params"]["diagnostics"][0]["range"]["start"]["character"],
        20
    );
    assert_eq!(replies[8]["params"]["diagnostics"], json!([]));
    assert_eq!(replies[9]["error"]["code"], -32601);
    assert_eq!(replies[10]["result"].as_array().unwrap().len(), 8);
}

#[test]
fn workspace_navigation() {
    let dir = std::env::temp_dir().join(format!("qedo lsp {}", std::process::id()));
    let root = dir.join("work");
    fs::create_dir_all(root.join("models")).unwrap();
    let url = |path: &std::path::Path| Url::from_file_path(path).unwrap().to_string();
    let uri = url(&root.join("models/demo.qed"));
    let java = root.join("Bank.java");
    fs::write(
        &java,
        "class Bank {\n /*😀*/ void pay() {}\n void other() {}\n}",
    )
    .unwrap();
    fs::write(root.join("Copy.java"), "class Bank {}").unwrap();
    fs::write(dir.join("outside.java"), "class Bank {}").unwrap();
    let src="@location(\"../Bank.java\")\nmodel \"Bank\"\naction other:\n    when true\nactor Worker:\n    @bind(\"pay\")\n    action submit:\n        when true";
    let go = |id, l, c| request(&uri, id, "definition", l, c);
    let mut messages = vec![
        open(&uri, src),
        go(1, 5, 8),
        go(2, 2, 9),
        go(3, 7, 10),
        go(4, 6, 12),
    ];
    for (i, path) in [
        "./../missing.java",
        "..",
        "../../outside.java",
        "/outside.java",
    ]
    .iter()
    .enumerate()
    {
        let new = src.replace("../Bank.java", path);
        messages.push(json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":i+2},"contentChanges":[{"text":new}]}}));
        messages.push(go(5 + i as i32, 5, 7));
    }
    let replies = session(
        json!({"workspaceFolders":[{"name":"demo","uri":url(&root)}]}),
        messages,
    );
    assert_eq!(replies[1]["result"]["uri"], url(&java), "{replies:?}");
    assert_eq!(
        replies[1]["result"]["range"],
        json!({"start":{"line":1,"character":13},"end":{"line":1,"character":16}})
    );
    assert_eq!(replies[2]["result"]["range"]["start"]["line"], 2);
    assert!(replies[3]["result"].is_null());
    assert_eq!(replies[4]["result"], replies[1]["result"]);
    let partial = r#"model "Bank"
action unrelated:
    when true
@location("missing")
actor Unfinished:
    action pending:
        when true
actor Teller:
    action unmapped:
        when true
    @bind("../Bank.java","Bank.pay")
    action submit:
        when true"#;
    let jumps = session(
        json!({"rootUri":url(&root)}),
        vec![open(&uri, partial), go(1, 10, 8), go(2, 11, 12)],
    );
    assert_eq!(jumps[1]["result"], replies[1]["result"]);
    assert_eq!(jumps[2]["result"], replies[1]["result"]);
    for (i, err) in [
        "no matching",
        "ambiguous host",
        "outside workspace",
        "relative paths",
    ]
    .iter()
    .enumerate()
    {
        let reply = &replies[6 + i * 2];
        assert_eq!(reply["error"]["code"], -32803, "{reply}");
        assert!(
            reply["error"]["message"].as_str().unwrap().contains(err),
            "{reply}"
        );
    }
    assert_eq!(
        session(json!({}), vec![open(&uri, src), go(1, 5, 8)])[1]["result"],
        Value::Null
    );
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(dir.join("outside.java"), root.join("link.java")).unwrap();
        let linked = src.replace("Bank.java", "link.java");
        let replies = session(
            json!({"rootUri":url(&root)}),
            vec![open(&uri, &linked), go(1, 5, 7)],
        );
        assert!(replies[1]["error"]["message"]
            .as_str()
            .unwrap()
            .contains("symlinks"));
    }
    // A method of Go in another file than its type.
    let jar = root.join("jar");
    fs::create_dir_all(&jar).unwrap();
    fs::write(jar.join("jar.go"), "package jar\ntype Jar struct{}\n").unwrap();
    fs::write(
        jar.join("take.go"),
        "package jar\n\nfunc (j *Jar) Take() {}\n",
    )
    .unwrap();
    let uri = url(&jar.join("jar.qed"));
    let model = "@location(\"jar.go\")\nmodel \"Jar\"\naction take:\n    when true\n";
    let replies = session(
        json!({"workspaceFolders":[{"name":"demo","uri":url(&root)}]}),
        vec![open(&uri, model), request(&uri, 1, "definition", 2, 9)],
    );
    let found = &replies[1]["result"];
    assert_eq!(found["uri"], url(&jar.join("take.go")), "{replies:?}");
    assert_eq!(
        found["range"],
        json!({"start":{"line":2,"character":14},"end":{"line":2,"character":18}})
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn outline() {
    let uri = "untitled:demo";
    let model = "model \"M\"\nconst N = 2\ntype T = a | b\nvar x: 0..1 = 0\ndef d = x\n\
        action Up:\n    x = 1\nchannel net: 0..1 max 1\nactor A:\n    var y: 0..1 = 0\n    \
        def e = y\n    timer t: 0..2\n    action Go:\n        y = 1\n    on 1 from net:\n        \
        y = 0\n    on crash:\n        y = 0\n    process:\n        stop\nmonitor \"m\":\n    \
        assert x < 2\nexpect \"r\": always x < 2\nscenario \"\": Up\nuse \"x.qed\" as L\n\
        expect";
    let replies = session(
        json!({}),
        vec![open(uri, model), request(uri, 1, "documentSymbol", 0, 0)],
    );
    let list = replies[1]["result"].as_array().unwrap();
    let short = |s: &Value| {
        let at = &s["selectionRange"]["start"];
        let end = &s["range"]["end"]["line"];
        format!(
            "{} {} {}:{} {end}",
            s["name"].as_str().unwrap(),
            s["kind"],
            at["line"],
            at["character"]
        )
    };
    let names: Vec<_> = list.iter().map(short).collect();
    let wanted = "N 14 1:6 1|T 10 2:5 2|x 13 3:4 3|d 12 4:4 4|Up 6 5:7 6|net 11 7:8 7|\
        A 5 8:6 19|m 7 20:8 21|r 7 22:7 22|(no name) 7 23:9 23|L 2 24:15 24";
    assert_eq!(names.join("|"), wanted);
    let actor = list.iter().find(|s| s["name"] == "A").unwrap();
    let parts: Vec<_> = actor["children"]
        .as_array()
        .unwrap()
        .iter()
        .map(short)
        .collect();
    let wanted = "y 13 9:8 9|e 12 10:8 10|t 8 11:10 11|Go 6 12:11 13|1 24 14:7 15|\
        crash 24 16:7 17|process 6 18:4 19";
    assert_eq!(parts.join("|"), wanted);
}

#[test]
fn format_the_current_buffer_only() {
    let uri = "untitled:format";
    let format = |id: u32| {
        json!({"method":"textDocument/formatting","id":id,
        "params":{"textDocument":{"uri":uri},"options":{"tabSize":2,"insertSpaces":false}}})
    };
    let change = |version: u32, text: &str| {
        json!({"method":"textDocument/didChange",
        "params":{"textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":text}]}})
    };
    let source = "action Go:\r\n  when true # 😀";
    let expected = "action Go:\n    when true  # 😀\n";
    let replies = session(
        json!({}),
        vec![
            open(uri, "var x: ="),
            format(1),
            change(2, source),
            format(2),
            format(3),
            change(3, expected),
            format(4),
            change(4, "var x:bool=true\n"),
            format(5),
            json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":uri}}}),
            format(6),
        ],
    );
    assert_eq!(replies[1]["result"], json!([]));
    let edit = json!([{"range":{"start":{"line":0,"character":0},"end":{"line":1,"character":16}},"newText":expected}]);
    assert_eq!(replies[3]["result"], edit);
    assert_eq!(replies[4]["result"], edit);
    assert_eq!(replies[6]["result"], json!([]));
    assert_eq!(
        replies[8]["result"][0]["range"]["end"],
        json!({"line":1,"character":0})
    );
    assert_eq!(replies[10]["error"]["code"], -32601);
}

#[test]
fn hover_resolves_uses_and_preserves_plain_documentation() {
    let uri = "untitled:hover";
    let ask = |id, line, col| request(uri, id, "hover", line, col);
    let replies=session(json!({}),vec![
        open(uri,"# ignored\r\n\r\n# A *flag*\r\n# 😀\r\nvar flag: bool = true\r\naction Go:\r\n    when flag\r\n"),
        ask(1,6,10),ask(2,4,4),ask(3,6,13),ask(4,2,5),ask(5,3,3),
    ]);
    let result = &replies[1]["result"];
    assert_eq!(
        result["contents"],
        json!({"kind":"plaintext","value":"var flag: bool = true\n\nA *flag*\n😀"})
    );
    assert_eq!(
        result["range"],
        json!({"start":{"line":6,"character":9},"end":{"line":6,"character":13}})
    );
    assert_eq!(replies[2]["result"]["contents"], result["contents"]);
    for reply in &replies[3..6] {
        assert_eq!(reply.get("result"), Some(&Value::Null));
    }
}

#[test]
fn rename_respects_shadowing_and_checks_capture() {
    let uri = "untitled:rename";
    let edit = |id, line, col, name: &str| {
        let mut r = request(uri, id, "rename", line, col);
        r["params"]["newName"] = json!(name);
        r
    };
    let replies = session(
        json!({}),
        vec![
            open(
                uri,
                "var x: 0..3 = 0\nvar y: 0..3 = 1\ndef f(x: 0..3) = x + y # x\n",
            ),
            request(uri, 1, "prepareRename", 2, 17),
            edit(2, 2, 17, "counted"),
            edit(3, 2, 6, "y"),
            edit(4, 1, 4, "x"),
            edit(5, 0, 4, "action"),
            edit(6, 0, 4, "a b"),
            edit(7, 0, 4, "_"),
            edit(8, 2, 25, "z"),
            edit(9, 0, 4, "total"),
        ],
    );
    let span =
        |col: u32| json!({"start":{"line":2,"character":col},"end":{"line":2,"character":col+1}});
    assert_eq!(replies[1]["result"], span(17));
    assert_eq!(
        replies[2]["result"]["changes"][uri],
        json!([
        {"range":span(6),"newText":"counted"},{"range":span(17),"newText":"counted"}])
    );
    for reply in &replies[3..8] {
        assert_eq!(reply["error"]["code"], -32803);
    }
    assert_eq!(replies[8].get("result"), Some(&Value::Null));
    assert_eq!(
        replies[9]["result"]["changes"][uri]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn rename_avoids_implicit_names() {
    let uri = "untitled:implicit";
    let mut messages=vec![open(uri,"type Count = 0..3\nactor A:\n    var counter: Count = 0\nexpect \"zero\": always A.counter == 0\n")];
    for (id, line, col, name) in [
        (1, 2, 9, "id"),
        (2, 0, 6, "bool"),
        (3, 0, 6, "int"),
        (4, 0, 6, "Amount"),
    ] {
        let mut r = request(uri, id, "rename", line, col);
        r["params"]["newName"] = json!(name);
        messages.push(r);
    }
    let replies = session(json!({}), messages);
    for reply in &replies[1..4] {
        assert_eq!(reply["error"]["code"], -32803);
    }
    assert_eq!(
        replies[4]["result"]["changes"][uri]
            .as_array()
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn rename_spawn_initializers_in_actor_scope() {
    let uri = "untitled:spawn";
    let src =
        "var j: 0..1 = 0\nactor W pool 2:\n    var j: 0..1 = 0\naction Add:\n    spawn W(j: j)\n";
    let edit = |id, name: &str| {
        let mut r = request(uri, id, "rename", 4, 12);
        r["params"]["newName"] = json!(name);
        r
    };
    let replies = session(
        json!({}),
        vec![
            open(uri, src),
            edit(1, "job"),
            edit(2, "job "),
            edit(3, "when"),
        ],
    );
    let edits = replies[1]["result"]["changes"][uri].as_array().unwrap();
    assert_eq!(edits.len(), 2);
    assert_eq!(edits[0]["range"]["start"], json!({"line":2,"character":8}));
    assert_eq!(edits[1]["range"]["start"], json!({"line":4,"character":12}));
    for reply in &replies[2..4] {
        assert_eq!(reply["error"]["message"], "Choose a valid Qedo identifier.");
    }
}

#[test]
fn protect_process_entry_in_both_directions() {
    let uri = "untitled:entry";
    let rename = |name: &str| {
        let mut r = request(uri, 1, "rename", 3, 14);
        r["params"]["newName"] = json!(name);
        r
    };
    for (old, new) in [("finish", "start"), ("start", "finish"), ("finish", "last")] {
        let src=format!("actor A:\n    process:\n        assert true\n        then {old}\n        assert true\nexpect \"done\": possible A is at {old}\n");
        let replies = session(json!({}), vec![open(uri, &src), rename(new)]);
        match new {
            "start" => assert_eq!(replies[1]["error"]["code"], -32803),
            "finish" => assert_eq!(replies[1].get("result"), Some(&Value::Null)),
            _ => assert_eq!(
                replies[1]["result"]["changes"][uri]
                    .as_array()
                    .unwrap()
                    .len(),
                2
            ),
        }
    }
}

#[test]
fn avoid_renaming_builtin_calls_as_variables() {
    let uri = "untitled:builtin";
    let src = "var len: 0..3 = 0\nvar size: 0..3 = 0\nexpect \"length\": always len([1]) == 1\n";
    let mut r = request(uri, 2, "rename", 1, 4);
    r["params"]["newName"] = json!("abs");
    let replies = session(
        json!({}),
        vec![open(uri, src), request(uri, 1, "prepareRename", 0, 4), r],
    );
    assert_eq!(replies[1].get("result"), Some(&Value::Null));
    assert_eq!(replies[2]["error"]["code"], -32803);
}

#[test]
fn actor_variable_does_not_own_global_calls() {
    let uri = "untitled:calls";
    let src =
        "def f() = 1\nactor A:\n    var f: 0..3 = 0\n    action Go:\n        assert f() == 1\n";
    let edit = |id, line, col| {
        let mut r = request(uri, id, "rename", line, col);
        r["params"]["newName"] = json!("g");
        r
    };
    let replies = session(
        json!({}),
        vec![open(uri, src), edit(1, 2, 8), edit(2, 0, 4)],
    );
    assert_eq!(
        replies[1]["result"]["changes"][uri]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        replies[2]["result"]["changes"][uri]
            .as_array()
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn check_view_names_with_the_compiler() {
    let uri = "untitled:view";
    let src = "var x: 0..3 = 0\naction Go:\n    x = 1\nview:\n    show total = x\n";
    let mut r = request(uri, 1, "rename", 0, 4);
    r["params"]["newName"] = json!("total");
    let replies = session(json!({}), vec![open(uri, src), r]);
    assert_eq!(
        replies[1]["error"]["message"],
        "This rename would introduce a compiler error."
    );
}

#[test]
fn hover_infers_constants_definitions_and_scoped_locals() {
    let uri = "untitled:inference";
    let src="const limit = 3\n# Ready now?\ndef ready = n < limit\nvar n: 0..3 = 0\naction Go:\n    when ready\n    let nextVal = n + 1\n    let (a, b) = (1, true)\n    pick k from 1..3\n    assert b and k > 0\n    n = nextVal\n";
    let ask = |id, l, c| request(uri, id, "hover", l, c);
    let replies = session(
        json!({}),
        vec![
            open(uri, src),
            ask(1, 2, 17),
            ask(2, 5, 10),
            ask(3, 10, 9),
            ask(4, 9, 11),
            ask(5, 7, 9),
            ask(6, 9, 17),
        ],
    );
    let hover = |i: usize| replies[i]["result"]["contents"]["value"].as_str().unwrap();
    assert_eq!(hover(1), "const limit = 3\nInferred type: int");
    assert_eq!(
        hover(2),
        "def ready = n < limit\nInferred type: bool\n\nReady now?"
    );
    assert_eq!(hover(3), "let nextVal = n + 1\nInferred type: int");
    assert!(hover(4).ends_with("Inferred type: bool"));
    assert!(hover(5).ends_with("Inferred type: int"));
    assert!(hover(6).contains("Inferred type:"), "{}", hover(6));
}

#[test]
fn hover_recognizes_loop_items_and_skips_invalid_models() {
    let uri = "untitled:loop";
    let src = "const flag = true\naction Go:\n    for i in 1..3:\n        assert i > 0\n";
    let replies = session(
        json!({}),
        vec![
            open(uri, src),
            request(uri, 1, "hover", 3, 15),
            request(uri, 2, "hover", 0, 7),
        ],
    );
    assert!(replies[1]["result"]["contents"]["value"]
        .as_str()
        .unwrap()
        .contains("Inferred type:"));
    assert_eq!(
        replies[2]["result"]["contents"]["value"],
        "const flag = true\nInferred type: bool"
    );
    let invalid = "def broken = missing > 1\n";
    let replies = session(
        json!({}),
        vec![open(uri, invalid), request(uri, 1, "hover", 0, 5)],
    );
    assert_eq!(replies[1]["result"]["contents"]["value"], invalid.trim());
}

#[test]
fn workspace_rename_tracks_imports_and_unsaved_documents() {
    let root = std::env::temp_dir().join(format!("qedo-rename-{}", std::process::id()));
    fs::create_dir_all(root.join("sub")).unwrap();
    let url = |name: &str| Url::from_file_path(root.join(name)).unwrap().to_string();
    let module = url("counter.qed");
    let client = url("sub/client.qed");
    let other = url("other.qed");
    let nested = url("nested.qed");
    fs::write(
        root.join("nested.qed"),
        "use \"other.qed\" as Parent\ndef indirect = Parent.A.n\n",
    )
    .unwrap();
    let src = "const N = 3\nvar n: 0..N = 0\ndef full = n == N\n";
    fs::write(root.join("counter.qed"), "const N = 1\n").unwrap();
    fs::write(root.join("sub/client.qed"), "var n: bool = true\n").unwrap();
    let using =
        "use \"../counter.qed\" as C with N = 2\nvar n: bool = false\ndef viewN = C.n\n# C.n\n";
    let closed = "use \"counter.qed\" as A\nuse \"counter.qed\" as B\ndef sum = A.n + B.n\n";
    fs::write(root.join("other.qed"), closed).unwrap();
    let edit = |uri: &str, id, line, col, name: &str| {
        let mut r = request(uri, id, "rename", line, col);
        r["params"]["newName"] = json!(name);
        r
    };
    let replies = session(
        json!({"rootUri":url("")}),
        vec![
            open(&module, src),
            open(&client, using),
            request(&client, 1, "prepareRename", 2, 14),
            edit(&client, 2, 2, 14, "count"),
            edit(&module, 3, 1, 4, "count"),
            edit(&client, 4, 0, 31, "Limit"),
            edit(&client, 5, 2, 14, "N"),
        ],
    );
    assert_eq!(
        replies[2]["result"]["start"],
        json!({"line":2,"character":14}),
        "{replies:?}"
    );
    let changes = &replies[3]["result"]["changes"];
    assert_eq!(changes, &replies[4]["result"]["changes"]);
    assert_eq!(changes[&module].as_array().unwrap().len(), 2);
    assert_eq!(changes[&other].as_array().unwrap().len(), 2);
    assert_eq!(changes[&nested][0]["newText"], "count");
    assert_eq!(
        changes[&client],
        json!([{"range":{"start":{"line":2,"character":14},"end":{"line":2,"character":15}},"newText":"count"}])
    );
    assert_eq!(
        replies[5]["result"]["changes"][&client][0]["newText"], "Limit",
        "{:?}",
        replies[5]
    );
    assert_eq!(replies[6]["error"]["code"], -32803);
    assert_eq!(fs::read_to_string(root.join("other.qed")).unwrap(), closed);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn workspace_rename_limits_disk_access_and_checks_importers() {
    let dir = std::env::temp_dir().join(format!("qedo-rename-root-{}", std::process::id()));
    let root = dir.join("inside");
    fs::create_dir_all(&root).unwrap();
    let url = |path: &std::path::Path| Url::from_file_path(path).unwrap().to_string();
    let init = json!({"workspaceFolders":[{"uri":url(&root),"name":"Demo"}]});
    let client = url(&root.join("use.qed"));
    let target = url(&root.join("data.qed"));
    let src = "var n: 0..1 = 0\n";
    fs::write(dir.join("outside.qed"), src).unwrap();
    fs::write(root.join("data.qed"), src).unwrap();
    let using = "use \"data.qed\" as D\ndef get = D.n\n";
    fs::write(root.join("unrelated.txt"), using).unwrap();
    for folder in ["src", "target", ".git", "node_modules"] {
        let sub = root.join(folder);
        fs::create_dir_all(&sub).unwrap();
        fs::write(
            sub.join("consumer.qed"),
            using.replace("data.qed", "../data.qed"),
        )
        .unwrap();
    }
    let mut edit = request(&client, 1, "rename", 1, 12);
    edit["params"]["newName"] = json!("count");
    let closed = session(init.clone(), vec![open(&client, using), edit.clone()]);
    let changes = &closed[1]["result"]["changes"];
    assert_eq!(changes.as_object().unwrap().len(), 3);
    assert_eq!(
        changes[url(&root.join("src/consumer.qed"))][0]["newText"],
        "count"
    );
    assert_eq!(changes[&target][0]["newText"], "count");
    let outside = using.replace("data.qed", "../outside.qed");
    let denied = session(init.clone(), vec![open(&client, &outside), edit.clone()]);
    assert_eq!(denied[1].get("result"), Some(&Value::Null));
    let broken = format!("{using}def invalid = missing + 1\n");
    let invalid = session(init, vec![open(&client, &broken), edit]);
    assert_eq!(invalid[1]["error"]["code"], -32803);
    fs::remove_dir_all(dir).unwrap();
}
