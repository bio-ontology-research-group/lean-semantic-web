#!/bin/bash
# Re-runs every tool on every input. DATA=$DATA by default.
DATA=${DATA:-$DATA}; S=$DATA/semweb-audit-scratch/newdefects/rdb; R=$(cd $(dirname $0); pwd)
# DBs: SQLite for morph-kgc, H2 for Ontop and RMLMapper, HSQLDB (in memory, -l) for r2rml-kit
rm -f $S/work/t.sqlite $S/work/h2db*; python3 -I -c "
import sqlite3;c=sqlite3.connect('$S/work/t.sqlite');c.executescript(open('$R/data.sql').read());c.commit()"
java -Xmx1g -cp $S/tools/h2-2.2.224.jar org.h2.tools.RunScript -url jdbc:h2:$S/work/h2db -user sa -script $R/data.sql
java -Xmx1g -cp $S/tools/h2-2.2.224.jar org.h2.tools.RunScript -url jdbc:h2:$S/work/h2db -user sa -script $R/data_h2_extra.sql
printf 'jdbc.url=jdbc:h2:%s/work/h2db\njdbc.driver=org.h2.Driver\njdbc.user=sa\njdbc.password=\n' $S > $S/work/ontop.properties
for m in o2 o2_withjoin o2_namesubj o11 o8 o9 o9b o9c; do
  [[ $m != o9b && $m != o9c ]] && (cd $R; ./run_morph.sh $m.ttl > out_morph_$m.log 2>&1)
  timeout 300 java -Xmx2g -cp $S/tools/rmlmapper-8.1.0-r380-all.jar:$S/tools/h2-2.2.224.jar be.ugent.rml.cli.Main -m $R/$m.ttl -dsn jdbc:h2:$S/work/h2db -u sa -p "" -s nquads > $R/out_rmlmapper_$m.txt 2>&1
  (cd $S/tools/ontop; ONTOP_JAVA_ARGS=-Xmx1g timeout 300 ./ontop materialize -m $R/$m.ttl -p $S/work/ontop.properties -f turtle -o $R/out_ontop_$m.ttl > $R/out_ontop_$m.log 2>&1)
  [[ $m != o9b && $m != o9c ]] && (cd $S/tools/r2k; java -cp "target/r2rml-kit-0.1-SNAPSHOT.jar:libs/*" org.d2rq.cli.dump_rdf -l $R/data.sql $R/$m.ttl > $R/out_r2rmlkit_$m.nt 2>$R/out_r2rmlkit_$m.log)
done
(cd $S/tools/r2k; java -cp "target/r2rml-kit-0.1-SNAPSHOT.jar:libs/*" org.d2rq.cli.dump_rdf --w3c -l $R/dm15.sql > $R/out_r2rmlkit_dm15.nt 2>$R/out_r2rmlkit_dm15.log)
