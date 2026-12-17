import java.nio.file.*; import java.util.*;
class Q { // reads queries from file: blocks separated by lines starting with "#### name"
  static LinkedHashMap<String,String> read(String f) throws Exception {
    LinkedHashMap<String,String> m=new LinkedHashMap<>(); String name=null; StringBuilder sb=new StringBuilder();
    for (String l: Files.readAllLines(Paths.get(f))) {
      if (l.startsWith("#### ")) { if(name!=null) m.put(name,sb.toString()); name=l.substring(5).trim(); sb=new StringBuilder(); }
      else sb.append(l).append("\n");
    }
    if(name!=null) m.put(name,sb.toString()); return m; }
}
