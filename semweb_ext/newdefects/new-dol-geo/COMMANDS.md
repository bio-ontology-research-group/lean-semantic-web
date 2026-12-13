# Commands for group new-dol-geo (DATA = <scratch>/newdefects/new-dol-geo)

Tools (all unpacked or downloaded under $DATA, nothing installed system-wide):
- Hets 0.108.0 (hets-server deb from the Hets PPA, Ubuntu 22.04 build, unpacked with dpkg-deb -x; libpcre3 and libmysqlclient21 unpacked next to it).
  Wrapper: `$DATA/runhets.sh -v2 -o th,pp.dol <file.dol>` (sets LD_LIBRARY_PATH, HETS_LIB, HETS_MAGIC).
- Apache Jena GeoSPARQL 6.3.0 (jena-geosparql with JTS 1.20.0, Apache SIS 1.6; resolved with Maven 3.9.9 into $DATA/geo/lib).
- Eclipse RDF4J 5.3.1 queryalgebra-geosparql (JTS 1.19.0, spatial4j 0.8; $DATA/rdf4j/lib). Version 6.1.0 needs Java 25, only Java 21 here.
- ROBOT 1.9.11 (OWL API, HermiT) from an earlier round: <scratch>/owl-structural/wild/jars/robot.jar
- Java 21 (OpenJDK 21.0.11).

Hets inputs are in cases/ndg-w-*.dol and cases/ndg-w2-*.dol (copies of the files run). Raw outputs in outputs/NDG-<n>.hets-*.txt.
Re-run all Hets cases: `$DATA/runall.sh` (writes the outputs, paths replaced by $DATA).

GeoSPARQL (Java 21, classes compiled from cases/*.java):
- `javac -cp "$DATA/geo/lib/*" -d jcls Q.java JenaGeo.java Jts.java`
- `javac -cp "$DATA/rdf4j/lib/*" -d jcls4 Q.java Rdf4jGeo.java R4F.java Jts.java`
- `java -Xmx2g -cp "jcls:$DATA/geo/lib/*" JenaGeo cases/ndg-geo-queries.rq`           -> outputs/jena.all.txt (split per entry: NDG-<n>.jena.txt)
- `java -Xmx2g -cp "jcls4:$DATA/rdf4j/lib/*" Rdf4jGeo cases/ndg-geo-queries-nocrs.rq` -> outputs/rdf4j-sparql.all.txt
  (RDF4J answers every geof:sf*/rcc8* call in SPARQL with an unbound result; calling the function classes directly works: R4F -> outputs/rdf4j-direct.all.txt)
- `java -cp "jcls:$DATA/geo/lib/*" Jts`  (JTS DE-9IM matrix and the printed patterns) -> outputs/jts.all.txt
- `java -Xmx2g -cp "jcls:$DATA/geo/lib/*" JenaGeo cases/ndg-geo-queries-annexb.rq` -> outputs/NDG-18.jena.txt
- OWL 2 DL check of the printed definition: `java -jar robot.jar validate-profile --profile DL --input cases/ndg-obs4-metric.ttl` (and `... reason --reasoner HermiT`) -> outputs/NDG-13.robot-*.txt

Id map: NDG-1..NDG-10 = dol Obs 1,2,3,4,5,6,7,8,10,16; NDG-11..NDG-20 = geosparql Obs 2,3,4,6,10,16,19,20,22,24.
Query labels in cases/ndg-geo-queries*.rq carry the NDG id.
