#!/usr/bin/env python3
"""Write LeanSemanticWeb/Specs/LabOp/Tables.lean from spec-model.json (the class and property
tables of sections 4 and 5 of the LabOP specification).

Usage: gen_tables.py spec-model.json > Tables.lean
"""
import json, sys
spec = json.load(open(sys.argv[1]))
uml_names = {c["name"] for c in spec if c["ns"] == "uml"}
depth = {"subsection": 1, "subsubsection": 2, "paragraph": 3, "subparagraph": 4}
SEC = {"uml": 4, "labop": 5}

def cls(ns, name):
    return f'⟨.{ns}, lcs% "{name}"⟩'

def typeref(t, kind):
    if t == "URI": return ".uri"
    if t in ("string", "integer", "boolean", "float"): return f".prim .{t}"
    if t in ("Identified", "TopLevel"): return f".cls {cls('sbol', t)}"
    if t == "Measure": return f".cls {cls('om', t)}"
    return f".cls {cls('uml' if t in uml_names else 'labop', t)}"

def card(p):
    return {(True, False): ".required", (False, False): ".optional",
            (False, True): ".zeroOrMore", (True, True): ".oneOrMore"}[(p["required"], p["many"])]

out = ['import LeanSemanticWeb.Specs.LabOp.Model', '/-!',
       '  LeanSemanticWeb.Specs.LabOp.Tables', '',
       '  The class descriptions of §4 (Imported UML Classes) and §5 (LabOP Data Model): one',
       '  `ClassSpec` per class, with the parent ("It is derived from"), the listed specializations',
       '  and every property statement ("The … property is REQUIRED/OPTIONAL and …") as printed.',
       '  Generated from the LaTeX source by `labop/scripts/extract_spec.py` and',
       '  `labop/scripts/gen_tables.py`; do not edit by hand.', '-/', '',
       'namespace LeanSemanticWeb.Specs.LabOp', '']
counters = {}
names = []
for c in spec:
    ns = c["ns"]; d = depth[c["level"]]
    cnt = counters.setdefault(ns, [0, 0, 0, 0])
    cnt[d - 1] += 1
    for i in range(d, 4): cnt[i] = 0
    sec = ".".join([str(SEC[ns])] + [str(x) for x in cnt[:d]])
    pns, pname = c["parent"].split(":")
    ident = f"{ns}{c['name']}"
    names.append(ident)
    how = {("value", False): "has a singleton value of type",
           ("reference", False): "contains a URI reference to an associated object of type",
           ("reference", True): "contains URI references to associated objects of type"}
    doc = f"§{sec} `{ns}:{c['name']}`. \"It is derived from {c['parent']}\""
    if c["specializations"]:
        doc += " \"and includes the following specializations: " + ", ".join(c["specializations"]) + "\""
    doc += "."
    for p in c["properties"]:
        doc += (f"\n\"The {p['name']} property is {'REQUIRED' if p['required'] else 'OPTIONAL'} and "
                f"{how[(p['kind'], p['many'])]} {p['type']}\".")
    out.append(f"/-- {doc} -/")
    out.append(f"def {ident} : ClassSpec where")
    out.append(f"  id := {cls(ns, c['name'])}")
    out.append(f'  sec := lcs% "{sec}"')
    out.append(f"  parent := some {cls(pns, pname)}")
    out.append("  specializations := [" + ", ".join(f'lcs% "{s}"' for s in c["specializations"]) + "]")
    out.append("  props := [" + (",\n    ".join(
        f"⟨⟨.{ns}, lcs% \"{p['name']}\"⟩, {card(p)}, .{p['kind']}, {typeref(p['type'], p['kind'])}⟩"
        for p in c["properties"])) + "]")
    out.append("")
out.append("/-- §4: the 49 imported UML classes, in document order. -/")
out.append("def umlClasses : List ClassSpec :=\n  [" + ", ".join(n for n in names if n.startswith("uml")) + "]")
out.append("")
out.append("/-- §5: the 14 LabOP classes, in document order. -/")
out.append("def labopClasses : List ClassSpec :=\n  [" + ", ".join(n for n in names if n.startswith("labop")) + "]")
out.append("")
out.append("end LeanSemanticWeb.Specs.LabOp")
print("\n".join(out))
