import org.apache.jena.rdf.model.*; import org.apache.jena.reasoner.*; import org.apache.jena.query.*; import org.apache.jena.vocabulary.*;
import java.nio.file.*; import java.util.*;
public class JenaProbe {
  static final String PFX="PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> ";
  public static void main(String[] a) throws Exception {
    String D=a[0]; List<String> rows=Files.readAllLines(Paths.get(D+"/probes.tsv")); rows.remove(0);
    System.out.println("Jena "+org.apache.jena.Jena.VERSION);
    for (String level: new String[]{"full","default","simple"}) {
      StringBuilder sb=new StringBuilder();
      for (String r: rows) { String[] f=r.split("\t");
        Model base=ModelFactory.createDefaultModel(); base.read(D+"/"+f[1]+".ttl","TTL");
        Reasoner rs=ReasonerRegistry.getRDFSReasoner();
        rs.setParameter(ReasonerVocabulary.PROPsetRDFSLevel, level);
        InfModel inf=ModelFactory.createInfModel(rs, base);
        String res; try (QueryExecution qe=QueryExecutionFactory.create(PFX+f[2], inf)) { res=""+qe.execAsk(); } catch(Exception e){res="ERR "+e.getClass().getSimpleName();}
        sb.append(f[0]+"="+res+" ");
      }
      System.out.println("RDFS-"+level+" | "+sb);
    }
    // also the RDFS "rule-based" reasoner variants
    for (String[] cfg: new String[][]{{"rdfs-fb","RDFS_FB"},{"rdfs-hybrid","RDFS_HYBRID"},{"rdfs-bwd","RDFS_BWD"}}) { }
    StringBuilder sb=new StringBuilder();
    for (String r: rows) { String[] f=r.split("\t");
        Model base=ModelFactory.createDefaultModel(); base.read(D+"/"+f[1]+".ttl","TTL");
        Reasoner rs=ReasonerRegistry.getOWLMicroReasoner();
        InfModel inf=ModelFactory.createInfModel(rs, base);
        String res; try (QueryExecution qe=QueryExecutionFactory.create(PFX+f[2], inf)) { res=""+qe.execAsk(); } catch(Exception e){res="ERR "+e.getClass().getSimpleName();}
        sb.append(f[0]+"="+res+" ");
    }
    System.out.println("OWL-micro | "+sb);
  }
}
