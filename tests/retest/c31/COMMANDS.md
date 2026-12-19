# Commands (batch c31)
Work dir: . (HOME=work/home, TMPDIR=work/tmp, java -Xmx2g -Djava.io.tmpdir=work/tmp).
Tools: fastobo 0.14.2, pronto 2.7.4 (venv newdefects/new-obo/venv); ROBOT 1.9.11 (vocabularies/wild/jars/robot.jar, OWL API oboformat 4.5.29, HermiT, ELK);
SSSOM-Java sssom-cli 1.13.2 (Maven Central, tools/sssom-cli-1.13.2.jar); Z3 5.5.0 and cvc5 1.5.0 (pip, tools/venv).
- OBO cases: scripts/run3.sh cases/<case>.obo <id>   (fastobo+pronto via scripts/py_parse.py, ROBOT `convert -f ofn`, shown via scripts/ofn_show.py)
- Macro expansion (NOBO-12, OBO-FORMAT-O17): java -cp robot.jar:classes Expand cases/<case>.obo   (src/Expand.java calls org.obolibrary.oboformat.parser.XrefExpander)
- Frame merge (O16): java -cp robot.jar:classes Frames cases/<case>.obo
- SSSOM hash (NOBO-17): java -jar tools/sssom-cli-1.13.2.jar --no-stdout --extract 'mapping(0).special(hash)' cases/NOBO-17.<ex1|vec2>.sssom.tsv
- BFO-O2: tools/venv/bin/z3 cases/BFO-O2.<printed|antisym>.smt2 ; tools/venv/bin/python scripts/cvc5run.py <same> ;
  robot reason --reasoner hermit|elk -i cases/BFO-O2.bfo-core-plus-cycle.ofn (control: BFO-O2.control-inconsistent.ofn)
- Result JSON: scripts/build_json.py
