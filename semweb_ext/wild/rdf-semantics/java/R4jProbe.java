import org.eclipse.rdf4j.repository.sail.*; import org.eclipse.rdf4j.repository.*; import org.eclipse.rdf4j.sail.memory.*; import org.eclipse.rdf4j.sail.inferencer.fc.*; import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.sail.*;
import java.nio.file.*; import java.util.*; import java.io.*;
public class R4jProbe {
  static final String PFX="PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> ";
  public static void main(String[] a) throws Exception {
    String D=a[0]; List<String> rows=Files.readAllLines(Paths.get(D+"/probes.tsv")); rows.remove(0);
    System.out.println("RDF4J "+"5.1.3 (rdf4j-sail-inferencer-5.1.3.jar)" );
    for (String kind: new String[]{"SchemaCachingRDFSInferencer"}) {
      StringBuilder sb=new StringBuilder();
      for (String r: rows) { String[] f=r.split("\t");
        NotifyingSail base=new MemoryStore();
        Sail s = kind.startsWith("Schema") ? new SchemaCachingRDFSInferencer(base) : null;
        Repository repo=new SailRepository(s); repo.init();
        String res;
        try (RepositoryConnection c=repo.getConnection()) {
          c.add(new File(D+"/"+f[1]+".ttl"), "http://x/", RDFFormat.TURTLE);
          res=""+c.prepareBooleanQuery(PFX+f[2]).evaluate();
        } catch(Exception e){res="ERR "+e.getClass().getSimpleName()+" "+e.getMessage();}
        repo.shutDown();
        sb.append(f[0]+"="+res+" ");
      }
      System.out.println(kind+" | "+sb);
    }
  }
}
