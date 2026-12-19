# COMMANDS (batch c29). All runs with HOME=$W/home TMPDIR=$W/tmp, java -Xmx2g -Djava.io.tmpdir=$W/tmp. W = this directory.
Tools: hdt-java 3.0.10 (newdefects/new-rdf/hdtjava), Rust crate hdt 0.8.0 (rust/, built offline with cargo 1.95.0).
## HDT-O13 / HDT-O15
  rdf2hdt.sh -rdftype ntriples cases/hdt_example1.nt tmp/ex1.hdt
  python3 scripts/hdtpatch.py tmp/ex1.hdt tmp/p1.hdt '$dictprop=1;' '$$trprop=2;'     # adds names to dictionary / triples control info, CRC16 recomputed
  python3 scripts/hdtpatch.py tmp/ex1.hdt tmp/p2.hdt '$$$wrongdict=1;' '$$$bothprop=2;$trdollar=3;'
  python3 scripts/hdtpatch.py tmp/ex1.hdt tmp/p3.hdt '' '' '$g1=1;$$g2=2;$$$g3=3;'    # names in the file's global control info
  hdtSearch.sh tmp/pN.hdt ; rust/target/release/hdtq tmp/pN.hdt   -> outputs/HDT-O13.*.txt
  rdf2hdt.sh -rdftype ntriples cases/hdt_example6.nt tmp/ex6.hdt; python3 scripts/hdttriples.py tmp/ex6.hdt -> outputs/HDT-O15.*.txt
## IRI-LANG-*  (venv: rfc3986 2.0.0, yarl 1.25.1, hyperlink 21.0.0, django 6.1.4, werkzeug 3.1.9, rfc3987 1.3.8, langcodes 3.5.1; js/: bcp-47-normalize 3.0.0, @fluent/langneg 0.7.0; Jena 6.3.0 jars and OpenJDK 21 java.net.URI / Locale)
  venv/bin/python -I scripts/o1.py cases/IRI-LANG-O1.uris.txt ; java -cp tmp/cls:$J/* O1 cases/IRI-LANG-O1.uris.txt      (IRI-LANG-O1)
  venv/bin/python -I scripts/o3.py cases/IRI-LANG-O3.uris.txt ; java ... O3                                              (IRI-LANG-O3)
  node scripts/o7.mjs ... ; venv/bin/python -I scripts/o7.py ... ; java O7 ; (cd js && node o7b.mjs ../cases/IRI-LANG-O7.tags.txt)  (IRI-LANG-O7)
  java O8 (Locale.lookup); (cd js && node o8.mjs)                                                                         (IRI-LANG-O8)
## N3-*   ./run_n3.sh PREFIX FILES  runs N3.js 2.13.12 (Parser format N3), EYE (eyereasoner 21.1.28, deductive closure), eyeling 2.35.31, rdflib 7.6.0 (format n3)
  ./run_n3.sh N3-O4 cases/N3-O4_*.n3 ; ./run_n3.sh N3-O6 cases/N3-O6_*.n3 ; ./run_n3.sh N3-O9 ... (O9, O9d, O9e)
