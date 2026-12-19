D=<work>
exec java -Xmx2g -cp $D/newdefects/vocab2/java:$D/vocabularies/wild/jars/robot.jar Tool "$@" 2>&1 | grep -v "^SLF4J\|^log4j\|Picked up"
