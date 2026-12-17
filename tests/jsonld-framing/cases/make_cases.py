"""Writes the constructed framing cases and their manifest (manifest.jsonld). Run: python3 -I make_cases.py"""
import json
X = "http://example.org/"
ctx = {"@vocab": X}
lib = {"@context": {"@vocab": X, "contains": {"@type": "@id"}}, "@graph": [
    {"@id": X + "library", "@type": "Library", "location": "Athens", "contains": X + "book"},
    {"@id": X + "book", "@type": "Book", "creator": "Plato", "title": "The Republic", "contains": X + "chapter"},
    {"@id": X + "chapter", "@type": "Chapter", "title": "The Introduction"}]}
cases = []
def case(name, purpose, inp, frame, option=None, obs=None):
    json.dump(inp, open(name + '-in.jsonld', 'w'), indent=1)
    json.dump(frame, open(name + '-frame.jsonld', 'w'), indent=1)
    t = {"@id": "#" + name, "@type": ["jld:PositiveEvaluationTest", "jld:FrameTest"], "name": name,
         "purpose": purpose, "observation": obs, "input": name + "-in.jsonld", "frame": name + "-frame.jsonld"}
    if option: t["option"] = option
    cases.append(t)

# O4: @last in json-ld-1.1 mode (text: invalid @embed value)
case("o4-last-11", "@embed @last with the default processing mode json-ld-1.1", lib,
     {"@context": ctx, "@type": "Library", "contains": {"@embed": "@last"}}, obs="O4")
case("o4-first-11", "@embed @first with the default processing mode json-ld-1.1", lib,
     {"@context": ctx, "@type": "Library", "contains": {"@embed": "@first"}}, obs="O4")
# O5: frame array with two frame objects
case("o5-two-frames", "top-level frame is an array of two frame objects", lib,
     [{"@context": ctx, "@type": "Book"}, {"@context": ctx, "@type": "Chapter"}], obs="O5")
# O6: empty frame
case("o6-empty-map", "frame {} (expands to [])", lib, {}, obs="O6")
case("o6-empty-array", "frame [] (literal empty array)", lib, [], obs="O6")
case("o6-context-only", "frame with only @context", lib, {"@context": ctx}, obs="O6")
# O7: non-boolean flag values
case("o7-explicit-string", "@explicit given as the string \"true\"", lib,
     {"@context": ctx, "@type": "Book", "@explicit": "true", "title": {}}, obs="O7")
case("o7-explicit-number", "@explicit given as the number 1", lib,
     {"@context": ctx, "@type": "Book", "@explicit": 1, "title": {}}, obs="O7")
case("o7-explicit-true", "control: @explicit true", lib,
     {"@context": ctx, "@type": "Book", "@explicit": True, "title": {}}, obs="O7")
# O1 / O9: circular references and the record of embedded nodes
loop = {"@context": {"@vocab": X, "p": {"@type": "@id"}}, "@graph": [
    {"@id": X + "a", "@type": "T", "p": X + "b"}, {"@id": X + "b", "p": X + "a"}]}
case("o1-cycle-always", "a -> b -> a with @embed @always", loop,
     {"@context": ctx, "@type": "T", "@embed": "@always"}, obs="O1")
selfl = {"@context": {"@vocab": X, "p": {"@type": "@id"}}, "@graph": [
    {"@id": X + "a", "@type": "T", "p": X + "a", "q": "x"}]}
case("o1-self-always", "a -> a with @embed @always", selfl, {"@context": ctx, "@type": "T", "@embed": "@always"}, obs="O1")
case("o1-self-once", "a -> a with default @once (issue #30 shape)", selfl, {"@context": ctx, "@id": X + "a"}, obs="O1")
two = {"@context": {"@vocab": X, "contains": {"@type": "@id"}}, "@graph": [
    {"@id": X + "lib1", "@type": "Library", "contains": X + "book"},
    {"@id": X + "lib2", "@type": "Library", "contains": X + "book"},
    {"@id": X + "book", "@type": "Book", "title": "T"}]}
case("o9-two-parents-once", "two top-level matches share an embedded node, @once", two,
     {"@context": ctx, "@type": "Library"}, obs="O9")
case("o9-one-parent-twice-once", "one node references the same node through two properties, @once",
     {"@context": {"@vocab": X, "p": {"@type": "@id"}, "q": {"@type": "@id"}}, "@graph": [
         {"@id": X + "s", "@type": "S", "p": X + "o", "q": X + "o"}, {"@id": X + "o", "v": "x"}]},
     {"@context": ctx, "@type": "S"}, obs="O9")
# O10: @id match none, and the literal "@type property in frame" in step 2.1.2
nodes = {"@context": ctx, "@graph": [{"@id": X + "a", "@type": "T", "v": "1"}, {"@id": X + "b", "@type": "T", "v": "2"}]}
case("o10-id-match-none", "frame {\"@id\": []}", nodes, {"@context": ctx, "@id": []}, obs="O10")
case("o10-id-other-type-wildcard", "frame @id a and @type wildcard: does b match (literal step 2.1.2)?", nodes,
     {"@context": ctx, "@id": X + "a", "@type": {}}, obs="O10")
case("o10-id-other-type-wildcard-requireAll", "same with @requireAll true", nodes,
     {"@context": ctx, "@id": X + "a", "@type": {}, "@requireAll": True}, obs="O10")
# O11: match none on an absent property, no other property in the frame
case("o11-absent-match-none", "frame {\"creator\": []}: nodes without creator", lib,
     {"@context": ctx, "creator": []}, obs="O11")
# O20: two reverse properties; and @reverse with no referencing node
rev = {"@context": {"@vocab": X, "p": {"@type": "@id"}, "q": {"@type": "@id"}}, "@graph": [
    {"@id": X + "t", "@type": "Target"}, {"@id": X + "s1", "p": X + "t"}, {"@id": X + "s2", "p": X + "t"},
    {"@id": X + "s3", "q": X + "t"}]}
case("o20-two-reverse", "frame with two reverse properties, two subjects for one of them", rev,
     {"@context": ctx, "@type": "Target", "@reverse": {X + "p": {}, X + "q": {}}}, obs="O20")
case("o20-reverse-none", "frame with @reverse that nothing satisfies", rev,
     {"@context": ctx, "@type": "Target", "@reverse": {X + "r": {}}}, obs="O20")
# O23: @direction in value patterns
dirs = {"@context": ctx, "@id": X + "s", "@type": "S",
        "label": [{"@value": "a", "@language": "ar", "@direction": "rtl"}, {"@value": "b", "@language": "en", "@direction": "ltr"},
                  {"@value": "c", "@language": "en"}]}
case("o23-direction-pattern", "value pattern with @direction rtl", dirs,
     {"@context": ctx, "@type": "S", "label": {"@value": {}, "@language": {}, "@direction": "rtl"}}, obs="O23")
case("o23-direction-match-none", "value pattern with @direction [] (match none)", dirs,
     {"@context": ctx, "@type": "S", "label": {"@value": {}, "@language": {}, "@direction": []}}, obs="O23")
# O24: base IRI for compaction when input and frame are loaded from different URLs, no base option
rel = {"@context": {"@vocab": X}, "@id": "http://case.example/data/a", "@type": "T", "link": {"@id": "http://case.example/data/b"}}
case("o24-base-by-url", "input and frame loaded by URL, no base option; which base compacts @id?", rel,
     {"@context": {"@vocab": X}, "@type": "T"}, option={"byUrl": True, "noBase": True}, obs="O24")
case("o24-base-by-url-ctr-false", "same with compactToRelative false", rel,
     {"@context": {"@vocab": X}, "@type": "T"}, option={"byUrl": True, "noBase": True, "compactToRelative": False}, obs="O24")
# O13: value filtering by a value pattern (control on implementations; cf. Example 14)
case("o13-filter-values", "only values matching the pattern are output", dirs,
     {"@context": ctx, "@type": "S", "label": {"@value": {}, "@language": "ar"}}, obs="O13")
# O14: a typed value and a pattern without @type
typed = {"@context": ctx, "@id": X + "s", "@type": "S", "v": [{"@value": "1", "@type": X + "int"}, "2"]}
case("o14-typed-vs-untyped-pattern", "pattern {\"@value\": {}} (no @type) against a typed and a plain value", typed,
     {"@context": ctx, "@type": "S", "v": {"@value": {}}}, obs="O14")
# O18: @type default
case("o18-type-default", "@type default object on a node without @type", {"@context": ctx, "@id": X + "s", "name": "n"},
     {"@context": ctx, "@type": {"@default": X + "D"}, "name": {}}, obs="O18")

# O24 (second form): input and frame in different directories
import os
os.makedirs('o24/data', exist_ok=True); os.makedirs('o24/frames', exist_ok=True)
rel2 = {"@context": {"@vocab": X}, "@id": "http://case.example/o24/data/a", "@type": "T", "link": {"@id": "http://case.example/o24/data/b"}}
json.dump(rel2, open('o24/data/in.jsonld', 'w'), indent=1)
json.dump({"@context": {"@vocab": X}, "@type": "T"}, open('o24/frames/frame.jsonld', 'w'), indent=1)
for nm, opt in [("o24-dirs-default", {}), ("o24-dirs-ctr-true", {"compactToRelative": True}), ("o24-dirs-ctr-false", {"compactToRelative": False})]:
    o = {"byUrl": True, "noBase": True}; o.update(opt)
    cases.append({"@id": "#" + nm, "@type": ["jld:PositiveEvaluationTest", "jld:FrameTest"], "name": nm,
        "purpose": "input in o24/data/, frame in o24/frames/, loaded by URL, no base option " + json.dumps(opt) +
        ": 'a' = input URL is the base, '../data/a' = frame URL, absolute = null base",
        "observation": "O24", "input": "o24/data/in.jsonld", "frame": "o24/frames/frame.jsonld", "option": o})
# O8: node-pattern matching inside a named graph: which map is used for the value subjects
g8 = {"@context": {"@vocab": X}, "@graph": [
    {"@id": X + "g", "@graph": [{"@id": X + "s", "p": {"@id": X + "x"}}, {"@id": X + "x", "@type": "B"}]},
    {"@id": X + "x", "@type": "A"}]}
case("o8-node-pattern-in-named-graph", "inside graph g, s p x; x is a B in g and an A in the default graph; subframe p: {@type: B}",
     g8, {"@context": ctx, "@graph": {"@id": X + "g", "@graph": {"p": {"@type": "B"}}}}, obs="O8")
case("o8-node-pattern-in-named-graph-A", "same, subframe p: {@type: A}",
     g8, {"@context": ctx, "@graph": {"@id": X + "g", "@graph": {"p": {"@type": "A"}}}}, obs="O8")

# §4.2 step 2.9 (node patterns) in the default graph, and O8 with an @id-only node pattern
np = {"@context": {"@vocab": X, "p": {"@type": "@id"}}, "@graph": [
    {"@id": X + "s", "@type": "S", "p": X + "x"}, {"@id": X + "x", "@type": "A"}, {"@id": X + "t", "@type": "S", "q": "v"}]}
case("o8-node-pattern-default-B", "default graph only: s p x, x is an A; frame {p: {@type: B}} (step 2.9: s must not match)",
     np, {"@context": ctx, "p": {"@type": "B"}}, obs="O8")
case("o8-node-pattern-default-B-requireAll", "same with @type S and @requireAll", np,
     {"@context": ctx, "@type": "S", "@requireAll": True, "p": {"@type": "B"}}, obs="O8")
g8b = {"@context": {"@vocab": X}, "@graph": [
    {"@id": X + "g", "@graph": [{"@id": X + "s", "p": {"@id": X + "x"}}, {"@id": X + "x", "@type": "B", "r": "in-g"}]},
    {"@id": X + "y", "@type": "A"}]}
case("o8-node-pattern-named-only", "x exists only in graph g; subframe p: {r: {}} (x matches only if g's map is used)",
     g8b, {"@context": ctx, "@graph": {"@id": X + "g", "@graph": {"p": {"r": {}}}}}, obs="O8")
case("o8-id-pattern-named-only", "x exists only in graph g; subframe p: {@id: x}", g8b,
     {"@context": ctx, "@graph": {"@id": X + "g", "@graph": {"p": {"@id": X + "x"}}}}, obs="O8")
json.dump({"@context": {"jld": "https://w3c.github.io/json-ld-api/tests/vocab#"}, "@id": "",
           "baseIri": "http://case.example/", "sequence": cases}, open('manifest.jsonld', 'w'), indent=1)
print(len(cases), 'cases')
