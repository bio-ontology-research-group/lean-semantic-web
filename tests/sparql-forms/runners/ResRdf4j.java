import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.query.resultio.*; import org.eclipse.rdf4j.model.*; import org.eclipse.rdf4j.repository.sail.*; import org.eclipse.rdf4j.sail.memory.*; import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.impl.SimpleValueFactory;
import java.io.*; import java.util.*;
public class ResRdf4j {
  static String t(Value v){ if(v==null) return "UNBOUND"; if(v.isBNode()) return "_:b"; if(v.isLiteral()){ Literal l=(Literal)v; String s="\""+l.getLabel()+"\""; if(l.getLanguage().isPresent()) return s+"@"+l.getLanguage().get(); return s+"^^<"+l.getDatatype()+">";} return "<"+v.stringValue()+">"; }
  public static void main(String[] a) throws Exception {
    if(a[0].equals("read")){ File dir=new File(a[1]); String[] fs=dir.list(); Arrays.sort(fs);
      for(String f:fs){ TupleQueryResultFormat tf = f.endsWith(".srx")?TupleQueryResultFormat.SPARQL: f.endsWith(".srj")?TupleQueryResultFormat.JSON: f.endsWith(".csv")?TupleQueryResultFormat.CSV: f.endsWith(".tsv")?TupleQueryResultFormat.TSV:null; if(tf==null) continue;
        BooleanQueryResultFormat bf = f.endsWith(".srx")?BooleanQueryResultFormat.SPARQL: f.endsWith(".srj")?BooleanQueryResultFormat.JSON:null;
        String out; boolean isBool=false;
        try(InputStream in=new FileInputStream(new File(dir,f))){ String txt=new String(in.readAllBytes()); isBool = txt.contains("boolean"); }
        try(InputStream in=new FileInputStream(new File(dir,f))){
          if(isBool && bf!=null){ out="BOOLEAN="+QueryResultIO.parseBoolean(in,bf); }
          else { final List<String> rows=new ArrayList<>(); final List<String>[] vars=new List[1];
            QueryResultIO.parseTuple(in, tf, new AbstractTupleQueryResultHandler(){ public void startQueryResult(List<String> b){vars[0]=b;} public void handleSolution(BindingSet bs){ List<String> row=new ArrayList<>(); for(String n:vars[0]) row.add(n+"="+t(bs.getValue(n))); rows.add(String.join(" ",row)); } }, SimpleValueFactory.getInstance());
            out="vars="+vars[0]+" rows="+rows; }
        } catch(Throwable e){ String m=String.valueOf(e.getMessage()).replace('\n',' '); out="ERROR "+e.getClass().getSimpleName()+": "+m.substring(0,Math.min(160,m.length())); }
        System.out.println(f+": "+out);
      }
    } else {
      SailRepository rep=new SailRepository(new MemoryStore()); rep.init();
      try(SailRepositoryConnection c=rep.getConnection()){ c.add(new File(a[1]), "http://example.org/base/", RDFFormat.TURTLE);
        String q=new String(java.nio.file.Files.readAllBytes(new File(a[2]).toPath()));
        try(TupleQueryResult r=c.prepareTupleQuery(q).evaluate()){ QueryResultIO.writeTuple(r, a[3].equals("tsv")?TupleQueryResultFormat.TSV:TupleQueryResultFormat.CSV, System.out); } }
    }
  }
}
