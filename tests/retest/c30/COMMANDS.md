# Commands, batch c30 (run 2026-12-19). W = .
All runs with HOME=$W/home, TMPDIR=$W/tmp, Java -Xmx2g -Djava.io.tmpdir=$W/tmp; no online services (packages only downloaded).

## Tools
- Apache Jena riot 6.3.0 (from rdf-model/wild/jena), pyoxigraph 0.5.14 + rdflib 7.2.1 (rdf-model/wild/venv), N3.js 2.13.12 (rdf-model/wild/js),
  raptor `rapper` 2.0.16 (system), Eclipse RDF4J 5.1.4 incl. rdf4j-rio-rdfjson-5.1.4.jar (downloaded from Maven Central into $W/rdf4j, reader rdf4j/RJ.java).
- RFC 6570: python uri-template 1.3.0, uritemplate 4.2.0 (newdefects/new-rdf/venv); npm url-template 3.1.1, uri-templates 0.2.0, uri-template-lite 26.11.0 (newdefects/new-rdf/web, linked as work/node_modules).
- RFC 8288: python requests 2.34.2, LinkHeader 0.4.3, httpx 0.29.0 ($W/venv); npm http-link-header 2.0.0, parse-link-header 2.0.0, li 1.3.0 (work/nm).
- RFC 7240: npm parse-prefer-header 1.0.0 (work/npm3). No second Prefer parser found (npm, PyPI searched).
- RFC 8785: python rfc8785 0.1.4 ($W/venv), npm canonicalize 2.1.0 (rdf-model/wild/js).
- HTTP clients (O24): curl 8.14.1, python requests 2.34.2 / httpx 0.29.0 / urllib (3.12), node 20.19.2 fetch (undici). Test server work/locsrv.py (a tiny local harness that only logs requests), random port 33414, stopped by pid.

## RDF/JSON (RDF-MISC-O13..O19): cases/O1*.json
    ./run_rj.sh PREFIX file...      # runs riot --syntax=rdfjson, rdf4j RJ, rapper -i json; outputs/PREFIX.<tool>.txt (renamed RDF-MISC-<PREFIX>.*)
    ./run_rj.sh O14 O14_ex7_literal.json O14_ex7_fixed.json
    ./run_rj.sh O13 O13_dup_root_key.json O13_dup_pred_key.json O13_empty_lang.json O13_uppercase_keys.json O13_object_not_array.json
    ./run_rj.sh O15 O15_bnode_labels.json O15_bnode_no_prefix.json O15_bnode_bad_label.json
    ./run_rj.sh O16 O16_datatype_variants.json O16_lang_and_datatype.json O16_lang_and_integer.json
    ./run_rj.sh O17 O17_extra_key.json O17_no_value.json O17_no_type.json O17_lang_on_uri.json
    ./run_rj.sh O19 O19_ex5.json O19_ex5_wellformed.json
## RDF-MISC-O10 (TriG)
    riot --syntax=trig --output=nquads cases/O10_ex21_*.trig; rapper -i trig -o nquads ...; work/trig_runs.py rdflib|oxigraph ...; node _nd_run_n3.mjs TriG ...
## RFC 6570 (WEB-RFCS-O4,5,6): cases/uritpl_cases.json
    venv-python -I work/uritpl.py cases/uritpl_cases.json O4 O5 O6 ; (cd work && node uritpl.mjs ../cases/uritpl_cases.json O4 O5 O6)
## RFC 8288 and LDP Link examples: cases/links_cases.json (groups O8 O13 O22 O23)
    venv-python -I work/links.py cases/links_cases.json O8 O13 O22 O23 ; (cd work/linkrun && node links.mjs ../../cases/links_cases.json O8 O13 O22 O23)
## RFC 7240: (cd work/npm3 && node prefer.cjs 'return=minimal, return=representation' ... )
## RFC 8785 X1: work/jcs.py, work/jcsjs/jcs.mjs
## RDF-MISC-O24: python -I work/locsrv.py PORT LOG & ; work/loctest.py, curl -s -L, work/fetch.mjs against it
