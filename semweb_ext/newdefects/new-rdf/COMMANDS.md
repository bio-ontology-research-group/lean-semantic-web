# Commands (report audit/semweb/newdefects/new-rdf.md, ids NRDX-n), run 2026-12-12

DATA = scratch root `<scratch>`, REPO = the repository. Saved logs have both
paths replaced by `$DATA` and `$REPO`. Bnode labels in `outputs/NRDX-1.jena.txt` were renamed to `_:b1 ...` in order of appearance.
Scratch and installs for this group: `$DATA/newdefects/new-rdf/` (about 120 MB: venv, npm packages, hdt-java 3.0.10, downloaded
current drafts under `dl/`). Reused tools: `$DATA/rdf-model/wild` (Jena riot 6.3.0, pyoxigraph 0.5.14, rdflib 7.2.1, N3.js 2.13.12 under js/),
`$DATA/newdefects/data-web/venv` (rdflib 7.6.0, language-tags 1.3.2), `$DATA/rif/wild/npm` (eyereasoner 21.1.28 = EYE in swipl-wasm),
system `rapper` 2.0.16, OpenJDK 21.0.11, node 20.19.2, Python 3.12.12.
Installed here: `venv` (pip: uri-template 1.3.0, uritemplate 4.2.0, requests 2.34.2), `web/` (npm: url-template 3.1.1, uri-templates 0.2.0,
uri-template-lite 26.11.0, parse-link-header 2.0.0, http-link-header 2.0.0), `lang/` (npm: language-tags 2.1.0), `eyeling/` (npm eyeling 2.35.31),
`hdtjava/` (hdt-java-package 3.0.10 from Maven Central). `pip download` of `hdt`/`rdflib-hdt` found no wheel, so no Python HDT library.

Online reading only (read-only, no posting): `gh api repos/w3c/rdf-turtle`, `w3c/rdf-xml`, `w3c/N3`, `w3c/rdf-tests` (issue lists and test files),
current editor's drafts from w3c.github.io (rdf-turtle, rdf-xml) and `w3c-cg.github.io/N3` (via `gh api repos/w3c-cg/N3/contents/...`),
rfc-editor.org errata pages for RFC 5646, 4647, 6570, 7240, 8288, RFC 7230 text, the IANA language-tag-extensions registry.

## Inputs
`cases/`: Turtle (`turtle_*.ttl`), RDF/XML (`xml_*.rdf`, `t_rdf12-xml-*.rdf` = W3C rdf-tests files fetched with `gh api`), N3 (`n3_*.n3`),
`hdt_example1.nt`, `iana_language_tag_extensions_registry.txt`.

## Runs (cwd = `$REPO/semweb_ext/newdefects/new-rdf/cases`)

    # NRDX-1  (Turtle 1.2)
    $DATA/rdf-model/wild/jena/ex/apache-jena-6.3.0/bin/riot --syntax=turtle --output=ntriples turtle_*.ttl
    $DATA/rdf-model/wild/venv/bin/python -I ../scripts/oxi.py turtle_*.ttl            # pyoxigraph 0.5.14
    $DATA/rdf-model/wild/venv/bin/python -I ../scripts/rdflib_ttl.py turtle_*.ttl     # rdflib 7.2.1 (no RDF 1.2: syntax error)
    (cd $DATA/rdf-model/wild/js && node _nd_run_n3.mjs Turtle $PWD/turtle_*.ttl)       # N3.js 2.13.12

    # NRDX-2, 3, 4  (RDF/XML 1.2)
    ../scripts/run_rdfxml.sh NRDX-2 xml_ex23_annotation.rdf xml_annot_on_node.rdf xml_annot_as_property.rdf
    ../scripts/run_rdfxml.sh NRDX-3 t_rdf12-xml-dir-02.rdf xml_its_dir_withversion.rdf xml_version_on_node.rdf xml_annot_noversion.rdf t_rdf12-xml-tt-01.rdf
    ../scripts/run_rdfxml.sh NRDX-4 xml_ex22_parsetype_triple.rdf t_rdf12-xml-tt-01.rdf t_rdf12-xml-tt-02.rdf
      (runs Jena riot --syntax=rdfxml, pyoxigraph, rdflib 7.6.0 format=xml, rapper -i rdfxml)

    # NRDX-7, 8, 11  (N3): per tool, one output file per entry
    node n3js_n3.mjs FILES        # N3.js Parser format N3 (copy of scripts/n3js_n3.mjs, run next to node_modules)
    node eye_run.mjs FILES        # eyereasoner n3reasoner, output deductive_closure
    node node_modules/eyeling/eyeling.js FILE
    $DATA/newdefects/data-web/venv/bin/python -I ../scripts/rdflib_n3.py FILES
    FILES: NRDX-7 = n3_at_keywords n3_at_is_of n3_at_has n3_at_true n3_bare_keywords; NRDX-8 = n3_negative_number n3_negative_rule; NRDX-11 = n3_replace

    # NRDX-12  RFC 5646 validity
    $DATA/newdefects/data-web/venv/bin/python -I ../scripts/lang_valid.py ; (cd $DATA/newdefects/new-rdf/lang && node lang_valid.mjs)
    # NRDX-13  RFC 4647 lookup with extended ranges
    javac -d $DATA/newdefects/new-rdf/java ../scripts/Lookup.java && java -Xmx256m -cp $DATA/newdefects/new-rdf/java Lookup
    # NRDX-14  field-name production against the real IANA registry
    python3 -I ../scripts/fieldname_check.py iana_language_tag_extensions_registry.txt
    # NRDX-15  RFC 6570 apostrophe
    $DATA/newdefects/new-rdf/venv/bin/python -I ../scripts/uritpl.py ; (cd $DATA/newdefects/new-rdf/web && node uritpl.mjs)
    # NRDX-16, 18  RFC 8288 link parsing
    $DATA/newdefects/new-rdf/venv/bin/python -I ../scripts/links.py ; (cd $DATA/newdefects/new-rdf/web && node links.mjs)
    # NRDX-19  HDT: printed Algorithm 1 on Example 6 bitmaps, and hdt-java on the Example 1 graph
    python3 -I ../scripts/hdt_algorithm1.py
    hdt-java-package-3.0.10/bin/rdf2hdt.sh -rdftype ntriples cases/hdt_example1.nt ex1.hdt
    printf 'http://dbpedia.org/resource/page2 ? ?\nexit\n' | hdt-java-package-3.0.10/bin/hdtSearch.sh ex1.hdt
    # NRDX-20  strings of the produced file
    strings -n 4 ex1.hdt | head -20
    # NRDX-17  grep of RFC 7230 for a rule named word (text from rfc-editor.org)

Not saved as files (read in the terminal): the `gh api` issue lists, the rfc-editor errata pages (the saved copies under
`full/*/src/errata-*.txt` give the same statuses; rfc-editor pages of 12 Dec 2026 were checked for later errata: RFC 5646 has 5457, 8711, 8712;
RFC 4647 has 8838, 8287, 8253; RFC 6570 has 6937, 3733; RFC 8288 has 5878, 5319, 9091, 5168, 5169, 9381, 9024; RFC 7240 has 4439, 4316, 4625, 4955, 5282, 4317).
