#!/usr/bin/env python3
"""Extract the class and property tables of the LabOP specification (sections 4 and 5) as JSON.

Usage: extract_spec.py SPEC_DIR > spec-model.json
Reads umlDataModel.tex and labopDataModel.tex. Each class entry records the section heading
level, the stated parent, the stated specializations, and for each property the stated
requirement (REQUIRED/OPTIONAL), number (one/many), kind (value/reference) and type.
"""
import json, re, sys, pathlib

PRIM = ["URI", "string", "integer", "boolean", "float"]

def parse(path, ns):
    text = pathlib.Path(path).read_text()
    classes = []
    names = re.findall(r"\\(?:sub)*(?:section|paragraph)\{(\w+)\}", text)
    parts = re.split(r"\\((?:sub)*(?:section|paragraph))\{(\w+)\}%?", text)
    # parts: [pre, level, name, body, level, name, body, ...]
    known = set(names) | {"Identified", "TopLevel", "Measure", "Parameter", "Behavior",
                          "ActivityNode", "ActivityEdge", "LiteralSpecification", "Protocol"}
    for i in range(1, len(parts), 3):
        level, name, body = parts[i], parts[i + 1], parts[i + 2]
        m = re.search(r"It is derived from \\(\w+)\{(\w+)\}", body)
        parent = f"{m.group(1)}:{m.group(2)}" if m else None
        m = re.search(r"includes the following specializations: (.*?)\. %", body)
        specs = re.findall(r"\\\w+\{(\w+)\}", m.group(1)) if m else []
        m = re.search(r"This class includes the following properties: (.*?)\. %", body)
        listed = re.findall(r"\\\w+\{(\w+)\}", m.group(1)) if m else []
        props = []
        for pm in re.finditer(
            r"The \\\w+\{(\w+)\} property is (REQUIRED|OPTIONAL) and "
            r"(has a singleton value of type |contains a URI reference to an associated object of type |"
            r"contains URI references to associated objects of type )(\w+)", body):
            pname, req, how, rest = pm.groups()
            cands = sorted([k for k in list(known) + PRIM if rest.startswith(k)], key=len, reverse=True)
            typ = cands[0] if cands else rest
            props.append({
                "name": pname, "required": req == "REQUIRED",
                "many": how.startswith("contains URI references"),
                "kind": "value" if how.startswith("has a singleton") else "reference",
                "type": typ})
        classes.append({"ns": ns, "name": name, "level": level, "parent": parent,
                        "specializations": specs, "listed": listed, "properties": props})
    return classes

if __name__ == "__main__":
    d = pathlib.Path(sys.argv[1])
    out = parse(d / "umlDataModel.tex", "uml") + parse(d / "labopDataModel.tex", "labop")
    json.dump(out, sys.stdout, indent=1)
