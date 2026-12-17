import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.RepositoryConnection;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.rio.RDFFormat;
import org.eclipse.rdf4j.query.*;
import org.eclipse.rdf4j.model.*;
import java.io.*; import java.nio.file.*; import java.util.*;
public class RunRdf4j {
  static String t(Value v){ if(v==null) return "UNBOUND"; if(v instanceof BNode) return "_:bnode"; if(v instanceof Literal l){ String s="\""+l.getLabel()+"\""; if(l.getLanguage().isPresent()) return s+"@"+l.getLanguage().get(); return s+"^^<"+l.getDatatype()+">";} return "<"+v.stringValue()+">"; }
  public static void main(String[] a) throws Exception {
    File dir=new File(a[0]); String[] fs=dir.list((d,n)->(n.endsWith(".rq")||n.endsWith(".ru"))); Arrays.sort(fs);
    for(String f:fs){ String b=f.substring(0,f.length()-3);
      SailRepository repo=new SailRepository(new MemoryStore()); repo.init();
      try(RepositoryConnection c=repo.getConnection()){
        File ttl=new File(dir,b+".ttl"); if(ttl.exists()) c.add(ttl,"http://example.org/base/",RDFFormat.TURTLE);
        String q=Files.readString(new File(dir,f).toPath()); boolean q_ordered=q.toUpperCase().matches("(?s).*ORDER\\s+BY.*");
        if(f.endsWith(".ru")){ c.prepareUpdate(QueryLanguage.SPARQL,q).execute(); System.out.println(f+": UPDATE OK, triples now "+c.size()); continue; }
        Query qq=c.prepareQuery(QueryLanguage.SPARQL,q);
        List<String> out=new ArrayList<>();
        if(qq instanceof TupleQuery tq){ try(TupleQueryResult r=tq.evaluate()){ List<String> names=r.getBindingNames(); while(r.hasNext()){ BindingSet bs=r.next(); List<String> row=new ArrayList<>(); for(String n:names) row.add(n+"="+t(bs.getValue(n))); out.add(String.join(" ",row)); } } if(!q_ordered) Collections.sort(out); System.out.println(f+": rows("+out.size()+")="+out); }
        else if(qq instanceof BooleanQuery bq){ System.out.println(f+": ASK="+bq.evaluate()); }
        else if(qq instanceof GraphQuery gq){ try(GraphQueryResult r=gq.evaluate()){ while(r.hasNext()){ Statement s=r.next(); out.add(t(s.getSubject())+" "+t(s.getPredicate())+" "+t(s.getObject())); } } Collections.sort(out); System.out.println(f+": triples("+out.size()+")="+out); }
      } catch(Exception e){ System.out.println(f+": ERROR "+e.getClass().getSimpleName()+": "+String.valueOf(e.getMessage()).replace('\n',' ').substring(0,Math.min(200,String.valueOf(e.getMessage()).length()))); }
      repo.shutDown();
    }
  }
}
