# usage: run_ent.sh <hermit|elk|jfact> <files...> -- <checks...>   (Ent.java in cases/java, compiled with javac against robot.jar)
D=${DATA:?set DATA to the scratch root}
H=$(cd "$(dirname "$0")" && pwd)
exec java -Xmx2g -cp $H/java:$D/vocabularies/wild/jars/robot.jar Ent "$@" 2>&1 | grep -v "^SLF4J\|^log4j\|^20[0-9][0-9]-.*ERROR"
