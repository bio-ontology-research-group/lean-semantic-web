# Commands for batch c40 (work dir W = .)

Environment for every run: `export TMPDIR=$W/tmp HOME=$W/home`; Java always `-Xmx2g -Djava.io.tmpdir=$TMPDIR`; no network except `pip install` into `$W/venv`.
D = <work>/newdefects/new-dol-geo (tool installs of an earlier round, used read-only).

## Tools and versions
- Hets 0.108.0 (D/hets, via wrapper `$W/runh.sh` = D/runhets.sh with `-v2 -o th`, `$W/runp.sh` = parse only `-p -o pp.dol,pp.xml`; wrappers only filter the harmless magic-file warnings).
- Apache Jena GeoSPARQL 6.3.0 (JTS 1.20.0, SIS 1.6), classpath `$D/geo/lib/*`. RDF4J 5.3.1 queryalgebra-geosparql (JTS 1.19.0), classpath `$D/rdf4j/lib/*`. Java OpenJDK 21.0.11.
- ROBOT 1.9.11: <work>/owl-structural/wild/jars/robot.jar
- Python venv `$W/venv`: rdflib 7.6.0, geojson 3.3.0, shapely 2.2.0, abnf 2.9.1, jsonschema 4.26.0, pyshacl 0.40.2 (last two unused).
- Own small Java drivers in `$W/jsrc` (they only call the libraries above): RunQ (SPARQL on Jena, optional data file), Parse (Turtle parse), CrossLL (JTS random search), R4Dist/R4Cross/R4Defs/R4Rel/R4Ask (call RDF4J function classes directly, because RDF4J answers geof: calls in SPARQL with unbound).
  Compile: `javac -cp "$D/geo/lib/*" -d jcls jsrc/RunQ.java jsrc/Parse.java jsrc/CrossLL.java` and `javac -cp "$D/rdf4j/lib/*" -d jcls4 jsrc/R4*.java`.
  Run: `java -Xmx2g -cp "jcls:$D/geo/lib/*" RunQ <data.ttl|-> <query.rq>`; `java -Xmx2g -cp "jcls4:$D/rdf4j/lib/*" R4Cross` etc.

## DOL-O23, DOL-O24 (Hets)
- `./runp.sh cases/DOL-O23.keep_p.dol` (and keep_CASL, forget_p_keep_CASL) -> outputs/dolpp/
- `./runh.sh cases/DOL-O23.<name>.dol` -> outputs/DOL-O23.hets.<name>.txt
- `./runh.sh cases/DOL-O24.trans.dol` -> outputs/DOL-O24.hets.trans.txt

## GEOSPARQL-O1
- Jena: `java ... Parse cases/GEOSPARQL-O1.{eg,ex}-example.ttl`; rdflib: inline python `Graph().parse(file, format='turtle')` -> outputs/GEOSPARQL-O1.{jena,rdflib}.*.txt

## GEOSPARQL-O5
- `venv/bin/python cases/GEOSPARQL-O5.compare.py` (snippets copied from the document into cases/GEOSPARQL-O5.doc-snippets.ttl, vs full/geosparql/src/geo.ttl) -> outputs/GEOSPARQL-O5.rdflib.compare.txt
- `java -Xmx2g -jar robot.jar validate-profile --profile DL --input <file>` for the snippets and geo.ttl (annotation-property lines filtered) -> outputs/GEOSPARQL-O5.robot.*.txt

## GEOSPARQL-O11
- `java -cp "jcls:$D/geo/lib/*" CrossLL` (1.5M random line pairs, valid only) -> outputs/GEOSPARQL-O11.jts.random-search-valid.txt (first run without validity filter: ...random-search.txt)
- Jena: `RunQ - cases/GEOSPARQL-O11.{degA,degB,realcross}.rq`; RDF4J: `R4Cross`; bytecode constants of RDF4J sfCrosses via `javap -c -p -constants` (outputs/GEOSPARQL-O11.rdf4j.sfCrosses-constants.txt)

## GEOSPARQL-O12
- patterns read from geo.ttl by rdflib (cases/GEOSPARQL-O12.patterns.json); Jena `RunQ - cases/GEOSPARQL-O12.<case>.rq`; RDF4J `R4Defs`

## GEOSPARQL-O14
- `venv/bin/python cases/GEOSPARQL-O14.abnf.py` -> outputs/GEOSPARQL-O14.abnf-lib.txt (the undefined-rule-name listing in it is my own regex check, not a library feature)
- Jena `RunQ - cases/GEOSPARQL-O14.asdggs.rq`; rdflib lookup of dggsLiteral/DggsLiteral in geo.ttl

## GEOSPARQL-O15
- `venv/bin/python cases/GEOSPARQL-O15.validate.py`; Jena `RunQ - cases/GEOSPARQL-O15.asGeoJSON-*.rq`, `...geojson-literal-input.rq` (Jena cannot read GeoJSON literals: its GeoJSON datatype is not a geometry datatype in 6.3.0)

## GEOSPARQL-O17
- `RunQ cases/GEOSPARQL-O17.dim{4,1,2}.ttl cases/GEOSPARQL-O17.query.rq` (Jena), `R4Ask` (RDF4J memory store), `cases/GEOSPARQL-O17.rdflib.py`

## GEOSPARQL-O18
- Jena `RunQ - cases/GEOSPARQL-O18.<pattern>.rq` for five patterns -> outputs/GEOSPARQL-O18.jena.txt; RDF4J `R4Rel`

## GEOSPARQL-O23, GEOSPARQL-O26
- Annex C data extracted from the document into cases/GEOSPARQL-O26.data.ttl; Jena `RunQ cases/GEOSPARQL-O26.data.ttl cases/GEOSPARQL-O26.{printed,fixedprefix,distances}.rq`
- RDF4J `R4Dist` (its distance function accepts points only; recorded as failure, not used as evidence)
- go: prefix: Jena `Parse` and rdflib on cases/GEOSPARQL-O23.go-{prefix,fixed}.ttl

Final JSON written by `python3 build.py` (reads outputs/ so quoted output is verbatim) to <work>/defectdata/tests/c40.json
