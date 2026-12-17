import com.apicatalog.rdf.canon.RdfCanon;
import com.apicatalog.rdf.nquads.NQuadsReader;
import java.io.*; import java.nio.file.*; import java.security.MessageDigest; import java.util.*;
public class Run { public static void main(String[] a) throws Exception {
  for (String name : new String[]{"issue233","champin","hafeok_iri","control"}) {
    Map<String,Integer> c=new TreeMap<>(); int err=0;
    File[] fs=new File("../data/"+name).listFiles(); Arrays.sort(fs);
    for (File f: fs){ String h;
      try { RdfCanon canon=RdfCanon.create("SHA-256");
        try(NQuadsReader r=new NQuadsReader(new FileReader(f))){ r.provide(canon);} 
        StringBuilder sb=new StringBuilder(); canon.provide((java.util.function.Consumer<String>)sb::append);
        // sort lines
        String[] ls=sb.toString().split("\n"); List<String> l=new ArrayList<>(); for(String x:ls) if(!x.isEmpty()) l.add(x); Collections.sort(l);
        String out=String.join("\n",l)+"\n";
        h=HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(out.getBytes("UTF-8"))).substring(0,12);
        if(f.getName().equals("000.nq")) System.err.println(sb);
      } catch(Throwable e){ err++; h="ERR:"+e.getClass().getSimpleName()+":"+e.getMessage(); }
      c.merge(h,1,Integer::sum);}
    System.out.println("titanium-rdfc 4.1.1 "+name+" errors="+err+" "+c.size()+" distinct "+c);
  }}}
