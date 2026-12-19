# Batch c25, run 2026-12-19. WORK = .; HOME=$WORK/home, TMPDIR=$WORK/tmp, JAVA_TOOL_OPTIONS empty, java -Xmx2g.
Tools: pySHACL 0.40.2 + pyduktape2 0.5.0 (venv/, pip install "pyshacl[js]"), rdflib 7.6.0; TopBraid SHACL 1.5.0 (RuleUtil via retest/b13 TBRule, validation via TB2); Apache Jena 6.3.0 (shacl, shex); Corese 4.6.2;
shex.js @shexjs/cli 1.0.0-alpha.33 with shape-map 1.1.0 (newdefects/shex/npm); rudof 0.3.45; Python 3.12.12; Node 22.24.0; shacl-js 0.0.1 (npm, TopQuadrant) tried: "Cannot find validator for constraint component sh:JSConstraintComponent" (needs a local XHR shim to fetch libraries; no sh:js support), not used.
SHACL validation (O5): ./run_all.sh cases/O5/shapes.ttl cases/O5/data.ttl O5.aswritten (also shapes_repaired.ttl) -> outputs/O5.*.txt
Rules (O6, O8, O11): ./run_rules.sh cases/O6/rule.ttl O6 (pySHACL advanced=True via psrule.py; TopBraid RuleUtil.executeRules via TBRule)
JS (O13-O18, O20, O21): venv/bin/pyshacl --js -s shapes.ttl -df turtle -sf turtle -f turtle data.ttl (O14/15/20, O17, O18, O21); venv/bin/python -I psrule.py cases/js/rulefull_<c>.ttl --js (O13/O16). Library URLs are file:// paths (pySHACL loads local files); no network.
ShapeMaps (O3, O8, O9): ./run_sm.sh <dir> <abs shapemap file> <tag> (shex-validate -m, rudof shex-validate --shapemap-format compact, jena shex validate --map); npm/smparse.js runs the shape-map parser directly.
O1: python3 -I json.load, node JSON.parse on cases/sm1/*.json; rudof has no JSON ShapeMap reader ("not yet implemented").
Local HTTP server (python -m http.server on a random port) was started for the shacl-js attempt and stopped (pid 1472561).
