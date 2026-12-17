import org.apache.jena.rdf.model.*; import org.apache.jena.reasoner.*; import org.apache.jena.vocabulary.RDFS;
public class V { public static void main(String[] a){
 Model m = ModelFactory.createDefaultModel(); m.read("file:"+a[0],"TTL");
 for (String which : new String[]{"OWL","OWLMicro","OWLMini"}) {
  Reasoner r = which.equals("OWL")? ReasonerRegistry.getOWLReasoner() : which.equals("OWLMini")? ReasonerRegistry.getOWLMiniReasoner(): ReasonerRegistry.getOWLMicroReasoner();
  InfModel inf = ModelFactory.createInfModel(r, m);
  ValidityReport v = inf.validate();
  System.out.println("Jena "+which+": valid="+v.isValid()+" clean="+v.isClean());
  for (java.util.Iterator<ValidityReport.Report> i=v.getReports(); i.hasNext();) System.out.println("  "+i.next());
  Resource lat = inf.getResource("http://example.org/ex613#lat");
  System.out.println("  lat rdf:type rdfs:Literal inferred: "+inf.contains(lat, org.apache.jena.vocabulary.RDF.type, RDFS.Literal));
 } } }
