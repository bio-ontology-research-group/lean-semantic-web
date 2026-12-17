import java.util.regex.*; import java.nio.file.*; import java.util.*;
public class Pw { public static void main(String[] a) throws Exception {
 List<String[]> rx=new ArrayList<>(); for(String l:Files.readAllLines(Path.of("pw.tsv"))) rx.add(l.split("\t"));
 for(String u:Files.readAllLines(Path.of("pw.urls"))){ if(u.isEmpty())continue; StringBuilder sb=new StringBuilder(u);
  for(String[] r:rx) sb.append("\t").append(r[0]).append("=").append(Pattern.compile(r[1]).matcher(u).find()?"match":"no"); System.out.println(sb);}}}
