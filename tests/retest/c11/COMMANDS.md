# Batch c11 commands (work dir = this directory; HOME and TMPDIR point inside it)

Tools (all local): HL7 Java reference implementation org.hl7.fhir.core 7.0.10 (validator_cli.jar from the GitHub release, package cache in home/.fhir),
HAPI FHIR 8.10.0 (structures-r5 + Jena 5.2.0, jars fetched with coursier from Maven Central), rdflib 7.6.0, rfc3987 1.3.8, N3.js 2.13.12,
raptor `rapper` 2.0.16, jsonld-streaming-serializer 4.0.0, @digitalbazaar/cborld 8.1.0 and PyPI cborld 1.0.0 (inspected only),
ShEx.js (@shexjs/cli 1.0.0-alpha.33), rudof 0.3.45, shapetrees-java 0.9.12-SNAPSHOT (janeirodigital, built with Maven 3.9.9, lombok 1.18.34),
Python 3.12.12, Node 20.19.2, Java 21.0.11.
(The first, aborted validator run wrote a small terminology cache to /tmp/default-tx-cache; the tx.fhir.org connection it opened was the only network contact besides package downloads. Later runs used `-tx n/a`.)

## Helper programs
    tools/java/Conv.java   HL7 core: parse JSON/XML/TURTLE, write JSON/XML/TURTLE      (tools/conv.sh INFMT OUTFMT file)
    tools/java/Hapi.java   HAPI RDFParser: json2ttl | xml2ttl | ttl2json                (tools/hapi.sh MODE file)

## NDX-1
    node cases/ndx1.cjs cases/NDX-1.shuffled.nq            -> outputs/NDX-1.jsonld-streaming-serializer.txt
    tools/venv/bin/python cases/ndx1_rdflib.py cases/NDX-1.shuffled.nq tmp/ndx1_ser.json   -> outputs/NDX-1.rdflib.txt
## NDX-7   (inspection of both CBOR-LD libraries)  -> outputs/NDX-7.cborld-js-and-py.txt
## NDX-14
    tools/venv/bin/python cases/ndx14_py.py cases/NDX-14.stems.ttl ; node cases/ndx14_n3.cjs ... ; rapper -i turtle -o ntriples cases/NDX-14.stems.ttl
## NDX-19, 20, 21, 23  (shapetrees-java, Maven offline after first build)
    cd tools/st/shapetrees-java
    mvn -B -Dlombok.version=1.18.34 -DskipTests -pl shapetrees-java-core package
    mvn -B -Dlombok.version=1.18.34 -Dtest=C11RecordingTests -pl shapetrees-java-core,shapetrees-java-client-okhttp test   # NDX-21/23 (copy of the project's recursive plant test that records the PUTs)
    mvn -B -Dlombok.version=1.18.34 -Dtest=C11TreeTests      -pl shapetrees-java-core,shapetrees-java-client-okhttp test   # NDX-19/20
    (test sources: tools/st/shapetrees-java/shapetrees-java-client-okhttp/src/test/java/.../C11*.java, fixture .../fixtures/c11/trees-ttl.yaml)
## FHIR-RDF-O1 .. O14
    tools/conv.sh JSON TURTLE cases/<file>.json            (HL7 core writer)
    tools/conv.sh TURTLE JSON cases/<file>.ttl             (HL7 core parser)
    tools/hapi.sh json2ttl|xml2ttl|ttl2json cases/<file>   (HAPI)
    java -jar tools/validator_cli.jar cases/<file> -version 5.0 -tx n/a -level errors     (HL7 validator; O3, O12)
    rdflib / N3.js / rapper on cases/*.ttl (O2, O11); regex engines (O3): cases/ndx_o3.py, cases/ndx_o3.cjs, cases/Ndx3.java, grep -P
    shex-validate -x cases/fhirshex/narrative.shex -s Narrative -d cases/FHIR-RDF-O8.<a|b|c|d>*.ttl -n http://ex/n1     (ShEx.js; narrative.shex = verbatim shapes of the saved fhir.shex, built with cases/prune_shex.py)
    rudof validate -M shex -s cases/fhirshex/narrative.shex -m <(echo '<http://ex/n1>@<Narrative>') <data.ttl>
    PyShEx could not parse the EXTENDS-based schema ("Unable to parse shex file", outputs/FHIR-RDF-O8.pyshex.txt) and is not used.
    python3 cases/ndx_registry.py "home/.fhir/packages/hl7.terminology#7.5.0/package"        (O9, O14)
Note: the full fhir.shex (690 KB) did not finish in ShEx.js within 200 s; only excerpts were validated.
