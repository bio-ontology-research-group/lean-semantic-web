# Commands (batch c32, OBO Flat File Format and OBO Graphs)

Work directory W = .. Every run used
`HOME=$W/home TMPDIR=$W/tmp`, `java -Xmx2g -Djava.io.tmpdir=$W/tmp`, no network except the one download below.
Inputs are in cases/, complete outputs in outputs/ (named `<id>.<case>.<tool>.txt`).

Tools and versions
- ROBOT 1.9.11: <work>/vocabularies/wild/jars/robot.jar (reused, read-only)
- Python venv from an earlier round: <work>/newdefects/new-obo/venv
  with fastobo 0.14.2, pronto 2.7.4, obographs 0.1.0 (obographs-python), jsonschema 4.26.0, curies
- OBO Graphs JSON schema: <work>/full/obo-graphs/src/schema/obographs-schema.json
- owltools, GitHub release 2024-09-08 (only download of this round, ~48 MB):
  `curl -sSL -o tools/owltools https://github.com/owlcollab/owltools/releases/download/2024-09-08/owltools; cp tools/owltools tools/owltools.jar`

OBO format (OBO-FORMAT-O22, O23, O25, O35, O36, O40): script run_obo.sh <id> cases/<name>.obo does
    java -Xmx2g -jar robot.jar convert -i cases/<name>.obo -f ofn -o tmp/<name>.ofn      # output filtered into outputs/
    venv/bin/python -I cases/obo_parse.py cases/<name>.obo                               # fastobo and pronto
O36 extra: `venv/bin/python -I cases/O36_hdr.py cases/O36_hdr_comment.obo` (header clauses and pronto metadata).
O40 extra: `robot.jar reason -i cases/O40_syn.obo --reasoner ELK --equivalent-classes-allowed all -o tmp/O40_reason.ofn`,
           then pronto: terms, exact synonyms, equivalent_to.

OBO-FORMAT-O39 (serializer order):
    robot.jar convert -i cases/O39_remarks.obo -f obo -o tmp/rem.obo      # sorted remark clauses
    venv/bin/python -I cases/O39_rt.py cases/O39_remarks.obo               # fastobo.load/dumps and pronto.dump(format="obo")
    robot.jar convert -i cases/O39_split_axioms.obo -f obo|ofn ...         # also split_full_iri, single_full_iri, wrapped: ROBOT cannot read split/bare owl-axioms
    robot.jar convert -i cases/O39_from_owl.ofn -f obo -o tmp/O39_fromowl.obo   # ROBOT writes one owl-axioms clause

OBO-FORMAT-O28 (macro GCI table):
    robot.jar expand -i cases/O28_macro.ofn -o tmp/O28_exp.ofn             # ROBOT expand uses SPARQL CONSTRUCT templates, does not implement section 7
    java -jar tools/owltools.jar cases/O28_macro.ofn --expand-macros -o -f ofn tmp/O28_owltools.ofn   # replacement table
    java -cp tools/owltools.jar cases/GciDriver.java cases/O28_macro.ofn   # driver only calls owltools' MacroExpansionGCIVisitor.createGCIOntology()
    (same with cases/O28_macro_only.ofn)

OBO Graphs writers:
    robot.jar convert -i cases/og_axioms.ofn -f json -o tmp/og_axioms.json     # O3, O7, O9 (OWL side), O11, O12
    robot.jar convert -i cases/og_typeprop.ofn -f json ...; robot.jar convert -i cases/og_typeword.obo -f json ...   # O8
    robot.jar convert -i cases/og_meta.obo -f json ...                         # O9, O11
    venv/bin/python -I cases/og_pronto.py cases/og_meta.obo                    # pronto JSON writer (O9, O11, O8)
    robot.jar convert -i cases/og_equiv_a.ofn|og_equiv_b.ofn -f json ...       # O7 representative node
OBO Graphs readers (SCHEMA = obographs-schema.json):
    venv/bin/python -I cases/og_read.py SCHEMA cases/og_ctx_graph.json         # O4, also og_ctx_doc.json
    venv/bin/python -I cases/og_read.py SCHEMA cases/og_ctx_equiv.json         # O5; then cases/og_edges.py
    venv/bin/python -I cases/og_read.py SCHEMA cases/og_typeword_read.json; venv/bin/python -I cases/og_edges.py cases/og_typeword_read2.json   # O8
    venv/bin/python -I cases/og_avf_place.py SCHEMA                            # O3 placement of allValuesFromEdges
    venv/bin/python -I cases/og_equiv_read.py                                  # O7 member name equivalentNodesSets vs equivalenceSet
    venv/bin/python -I cases/og_syn_read.py                                    # O9 synonym pred local name vs IRI
ROBOT cannot read OBO Graphs JSON (it treats .json as JSON-LD and fails), so only writers were tested with it.
Known tool issue, unrelated: the jsonschema validator reports an unresolvable reference to Edge inside DomainRangeAxiom (O3 placement test).

Outputs of ids with no section of their own: O3/O7/O12 share outputs of og_axioms.ofn, O9/O11 share og_meta.obo.
No processes were left running (all Java and Python runs were foreground, short).
