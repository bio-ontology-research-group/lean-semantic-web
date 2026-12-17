// Expansion with the Rust json-ld crate 0.23.0 (src/main.rs of a cargo project).
// Usage: rust-runner <case-dir>   (only cases with "op": "expand")
use iref::IriBuf;
use json_ld::json_syntax::{JsonValue, JsonParse};
use json_ld::{JsonLdDocument, JsonLdOptions, JsonLdProcessor};
use std::collections::HashMap;
use std::path::Path;

fn parse(p: &Path) -> JsonValue {
    let s = std::fs::read_to_string(p).expect("read");
    JsonValue::parse_str(&s).expect("parse").0
}

fn main() {
    let dir = std::env::args().nth(1).expect("case dir");
    let dir = Path::new(&dir);
    let case: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(dir.join("case.json")).unwrap()).unwrap();
    if case["op"] != "expand" {
        println!("NOT SUPPORTED");
        return;
    }
    let mut loader: HashMap<IriBuf, JsonLdDocument> = HashMap::new();
    if let Some(docs) = case["docs"].as_object() {
        for (url, f) in docs {
            let iri = IriBuf::new(url.clone()).expect("iri");
            loader.insert(iri.clone(), JsonLdDocument::new(Some(iri), None, parse(&dir.join(f.as_str().unwrap()))));
        }
    }
    let base = case["base"].as_str().map(|b| IriBuf::new(b.to_string()).expect("base"));
    let input = JsonLdDocument::new(base.clone(), None, parse(&dir.join(case["input"].as_str().unwrap())));
    let mut options = JsonLdOptions::default();
    options.base = base;
    match input.expand_with(&loader, options) {
        Ok(expanded) => println!("{}", expanded.to_json()),
        Err(e) => println!("ERROR: {e}"),
    }
}
