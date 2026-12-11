import org.apache.jena.query.*; import org.apache.jena.rdf.model.*; import org.apache.jena.riot.*; import org.apache.jena.riot.resultset.*;
import org.apache.jena.sparql.resultset.*; import java.io.*; import java.util.*;
public class ResJena {
  static String t(RDFNode v){ if(v==null) return "UNBOUND"; if(v.isAnon()) return "_:b"; if(v.isLiteral()){ Literal l=v.asLiteral(); String s="\""+l.getLexicalForm()+"\""; if(!l.getLanguage().isEmpty()) return s+"@"+l.getLanguage(); return s+"^^<"+l.getDatatypeURI()+">";} return "<"+v.asResource().getURI()+">"; }
  public static void main(String[] a) throws Exception {
    if(a[0].equals("read")){ File dir=new File(a[1]); String[] fs=dir.list(); Arrays.sort(fs);
      for(String f:fs){ Lang lang = f.endsWith(".srx")?ResultSetLang.RS_XML: f.endsWith(".srj")?ResultSetLang.RS_JSON: f.endsWith(".csv")?ResultSetLang.RS_CSV: f.endsWith(".tsv")?ResultSetLang.RS_TSV:null; if(lang==null) continue;
        try(InputStream in=new FileInputStream(new File(dir,f))){
          SPARQLResult r = ResultsReader.create().lang(lang).build().readAny(in);
          if(r.isBoolean()) System.out.println(f+": BOOLEAN="+r.getBooleanResult());
          else { ResultSet rs=r.getResultSet(); List<String> vars=rs.getResultVars(); List<String> rows=new ArrayList<>(); while(rs.hasNext()){ QuerySolution s=rs.next(); List<String> row=new ArrayList<>(); for(String n:vars) row.add(n+"="+t(s.get(n))); rows.add(String.join(" ",row)); } System.out.println(f+": vars="+vars+" rows="+rows); }
        } catch(Throwable e){ String m=String.valueOf(e.getMessage()).replace('\n',' '); System.out.println(f+": ERROR "+e.getClass().getSimpleName()+": "+m.substring(0,Math.min(160,m.length()))); }
      }
    } else { // write <ttl> <rq> <fmt>
      Model m=ModelFactory.createDefaultModel(); RDFDataMgr.read(m,a[1]); String q=new String(java.nio.file.Files.readAllBytes(new File(a[2]).toPath()));
      try(QueryExecution qe=QueryExecutionFactory.create(q,m)){ ResultSet rs=qe.execSelect();
        if(a[3].equals("tsv")) ResultSetFormatter.outputAsTSV(System.out, rs); else ResultSetFormatter.outputAsCSV(System.out, rs); }
    }
  }
}
