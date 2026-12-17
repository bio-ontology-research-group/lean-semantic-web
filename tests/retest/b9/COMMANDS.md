# b9 commands (work dir = this directory)
Shape Trees (SHAPE-TREES-*): reference Java implementation janeirodigital/shapetrees-java (main, 0.9.12-SNAPSHOT, vocabulary namespace http://www.w3.org/ns/shapetrees#),
built from the GitHub tarball with Maven 3.9.9 (tools/), `-Dlombok.version=1.18.38 -DskipTests -Djacoco.skip=true install`, local repo m2/, JDK 21.
Classpath file: cp.txt (mvn dependency:build-classpath). Drivers (own code, in-memory document loader and resource accessor):
  javac -proc:none -cp "$(cat cp.txt):src/stj/shapetrees-java-main/shapetrees-java-core/target/classes" -d tmp/cls cases/java/Driver.java cases/java/Driver2.java
  java -Xmx2g -cp "...:tmp/cls" Driver O10|O3|O18         -> outputs/SHAPE-TREES-{O10,O3,O18}.shapetrees-java.txt
  java -Xmx2g -cp "...:tmp/cls" Driver2 plant-unplant     -> outputs/SHAPE-TREES-{O8,O14}.shapetrees-java.txt
  java -Xmx2g -cp "...:tmp/cls" Driver2 create            -> outputs/SHAPE-TREES-O17.shapetrees-java.txt
SHAPE-TREES-O25: schema file cases/shapetrees-schema.shex (copy of the spec's ShEx), data cases/SHAPE-TREES-O25*.ttl
  shex-validate (shex.js 1.0.0-alpha.33), PyShEx 0.9.0 (cases/pyshex-run.py), rudof 0.3.45 (shex-validate -s ... -n ... -l ...)
  tools from $DATA/semweb-audit-scratch/newdefects/shex
