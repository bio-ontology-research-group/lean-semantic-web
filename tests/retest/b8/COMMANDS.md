# Commands for batch b8 (work dir = this directory; TMPDIR=./tmp)
Installs: Maven 3.9.9 (tarball) -> java/lib via dependency:copy-dependencies (nanopub 1.107.0, trustyuri 1.24.1);
`venv`: pip install cborld (1.0.0, Python port of the Digital Bazaar library); `js`: npm install jsonld-streaming-parser (5.0.4) @digitalbazaar/cborld (8.1.0);
nanopub-py 2.3.0 / rdflib 7.6.0 from the earlier venv-np; shapetrees-java (janeirodigital, main branch tarball) built with -Dlombok.version=1.18.36.
## Trusty URI (NANOPUB-O13, O15)
    javac -cp "java/lib/*" -d cases/build cases/TrustyOrder.java
    java -Xmx2g -cp "java/lib/*:cases/build" TrustyOrder O13   # -> outputs/NANOPUB-O13.trustyuri-java.txt
    java -Xmx2g -cp "java/lib/*:cases/build" TrustyOrder O15
    <venv-np>/bin/python cases/trusty_py.py O13|O15            # nanopub-py's port of the trusty URI RA module
## Nanopub guideline criterion 3 (NANOPUB-O8)
    java -Xmx2g -cp "java/lib/*:cases/build" NpCheck cases/O8/*.trig
    <venv-np>/bin/python <earlier>/ndx15-check.py cases/O8/*.trig
## Streaming JSON-LD (JSONLD-EXTRAS-O3)
    cd js && node stream-test.mjs
## CBOR-LD (JSONLD-EXTRAS-O16, O17, O18, O21)
    cd js && node cbor-test.mjs O16|O17|O18|O21         # outputs/JSONLD-EXTRAS-<id>.cborld-js.txt
    venv/bin/python -I cases/cbor_test.py O16|O17|O18|O21   # outputs/...cborld-py.txt
## Shape Trees (NDX-22)
    cd stjava/shapetrees-java-main
    mvn -Dlombok.version=1.18.36 -pl shapetrees-java-client-okhttp -am -Dtest=DumpRootTests test   # DumpRootTests = copy of the recursive-plant test that prints the PUT bodies
