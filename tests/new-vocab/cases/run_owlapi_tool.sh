# usage: run_owlapi_tool.sh <Tool args>   (Tool = small OWL API driver of an earlier round; robot.jar bundles OWL API + HermiT + ELK)
D=${DATA:?set DATA to the scratch root}
exec java -Xmx2g -cp $D/newdefects/vocab2/java:$D/vocabularies/wild/jars/robot.jar:$D/vocabularies/wild/jars/openllet-dist-2.6.5.jar Tool "$@" 2>&1 | grep -v "^SLF4J\|^log4j"
