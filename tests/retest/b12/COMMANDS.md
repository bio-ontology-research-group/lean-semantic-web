# Commands, batch b12 (work dir = this directory; cases in cases/, outputs in outputs/)
Tools: RMLMapper 8.1.0-r380 (rdb/tools jar, JDK 21.0.11); CARML carml-app-rdf4j-1.5.0.jar (Maven Central io.carml.jar, CARML 1.0.0) on Temurin JDK 25.0.5 (tools/jdk25);
sssom-cli 1.13.2 (sssom-java GitHub release); sssom-py 0.4.23 (new-obo venv); Saxon-HE 12.5; Python 3.12.12; Node 20.19.2; morph-kgc 2.10.0 (tried, cannot map list-valued JSON references, not used).
RML (run in cases/):  java -Xmx2g -jar rmlmapper-8.1.0-r380-all.jar -m <case>.rml.ttl -s nquads
                      ../tools/jdk25/bin/java -Xmx2g -jar ../tools/carml.jar map -m <case>.rml.ttl -rsl .
  cases: RML-O5, RML-O6a/b, RML-O28, RML-O8 and RML-O8-<termtype>, RML-O14-{logical,target,both} (run from cases/run for RMLMapper, relative target paths), RML-O33 (+ -bogus, -fns, -legacy)
POWDER: java -cp Saxon-HE-12.5.jar:... net.sf.saxon.Transform -s:POWDER.powder.xml -xsl:powder2base.local.xsl -o:../outputs/POWDER.powder2base.saxon.xml
        python3 -I o24.py ; java O24.java ; node o24.js ; saxon Query o24.xq ; python3 -I pw.py ; java Pw.java ; saxon Query pw.xq (regexes in pw.tsv, backslashes before : / # @ dropped for XPath, stray bracket of stylesheet output removed)
SSSOM: java -jar tools/sssom-cli.jar in13.sssom.tsv -o ../../outputs/SSSOM-O13.sssom-java.out.tsv ; venv/bin/sssom convert in13.sssom.tsv -O tsv -o ... ; round trip: sssom convert on the sssom-java output
build.py writes the result JSON.
