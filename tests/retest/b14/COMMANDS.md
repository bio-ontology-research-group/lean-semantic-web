# b14 commands (work dir = this directory; installs: venv/ (pip), node/ (npm), rs/ rs2/ (cargo), go1/ (go), gems/ (ruby))
HDT files: hdt-java 3.0.10 `rdf2hdt.sh -rdftype ntriples cases/X.nt tmp/X.hdt`, queries via `hdtSearch.sh` (queries tmp/q14.txt);
hdt-rs 0.8.0: rs/target/release/conv (nt -> hdt), rs/target/release/hq (pattern queries).
Unsorted/hand-edited files: `python3 -I scripts/hdtpatch.py tmp/o14.hdt tmp/o14_uP.hdt unsortedP` (and unsortedO); layout dump: scripts/hdtparse.py.
HDT-O6: cases/HDT-O6.n{3,4,7,8}.nt converted by both tools, dumped with hdtparse.py.
HDT-O9: control information bytes of both files; tmp/spec_literal.hdt = text-style header + the real body.
N3: node n3js_n3.mjs / eye_run.mjs (from the earlier new-rdf group), eyeling.js with an appended rule; rdflib 7.6.0.
Links: venv/bin/python -I scripts/links_py.py cases/WEB-RFCS-O12.txt ; node scripts/links_js.mjs ; GEM_HOME=gems ruby scripts/links_rb.rb
VC: node/o12.mjs, scripts/o12.py, rs2 cargo run, scripts/o13.py (pydid), go1 `go run . files` (go-did).
Output file: scripts/build_out.py writes $DATA/lean-semantic-web-site/defectdata/tests/b14.json
