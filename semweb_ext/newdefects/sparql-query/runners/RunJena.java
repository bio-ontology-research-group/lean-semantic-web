import org.apache.jena.query.*; import org.apache.jena.rdf.model.*; import org.apache.jena.riot.RDFDataMgr; import org.apache.jena.riot.Lang;
import java.io.*; import java.nio.file.*; import java.util.*;
public class RunJena {
  static String t(RDFNode v){ if(v==null) return "UNBOUND"; if(v.isAnon()) return "_:bnode"; if(v.isLiteral()){ Literal l=v.asLiteral(); String s="\""+l.getLexicalForm()+"\""; if(!l.getLanguage().isEmpty()) return s+"@"+l.getLanguage(); return s+"^^<"+l.getDatatypeURI()+">";} return "<"+v.asResource().getURI()+">"; }
  public static void main(String[] a) throws Exception {
    File dir=new File(a[0]); String[] fs=dir.list((d,n)->(n.endsWith(".rq")||n.endsWith(".ru"))); Arrays.sort(fs);
    for(String f:fs){ String b=f.substring(0,f.length()-3);
      try{
        Model m=ModelFactory.createDefaultModel(); File ttl=new File(dir,b+".ttl");
        if(ttl.exists()) try(InputStream in=new FileInputStream(ttl)){ RDFDataMgr.read(m,in,"http://example.org/base/",Lang.TURTLE);} 
        String qs=Files.readString(new File(dir,f).toPath()); boolean q_ordered=qs.toUpperCase().matches("(?s).*ORDER\\s+BY.*");
        if(f.endsWith(".ru")){ org.apache.jena.update.UpdateAction.parseExecute(qs,m); System.out.println(f+": UPDATE OK, triples now "+m.size()); continue; }
        Query q=QueryFactory.create(qs);
        List<String> out=new ArrayList<>();
        try(QueryExecution qe=QueryExecutionFactory.create(q,m)){
          if(q.isSelectType()){ ResultSet r=qe.execSelect(); List<String> names=r.getResultVars(); while(r.hasNext()){ QuerySolution s=r.next(); List<String> row=new ArrayList<>(); for(String n:names) row.add(n+"="+t(s.get(n))); out.add(String.join(" ",row)); } if(!q_ordered) Collections.sort(out); System.out.println(f+": rows("+out.size()+")="+out); }
          else if(q.isAskType()){ System.out.println(f+": ASK="+qe.execAsk()); }
          else { Model r=qe.execConstruct(); r.listStatements().forEachRemaining(s->out.add(t(s.getSubject())+" "+t(s.getPredicate())+" "+t(s.getObject()))); Collections.sort(out); System.out.println(f+": triples("+out.size()+")="+out); }
        }
      } catch(Exception e){ String msg=String.valueOf(e.getMessage()).replace('\n',' '); System.out.println(f+": ERROR "+e.getClass().getSimpleName()+": "+msg.substring(0,Math.min(200,msg.length()))); }
    }
  }
}
