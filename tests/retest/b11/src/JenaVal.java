import org.apache.jena.rdf.model.*; import org.apache.jena.reasoner.*; import org.apache.jena.riot.RDFDataMgr; import java.util.*;
public class JenaVal { public static void main(String[] a) throws Exception {
  for (String f : a) { Model m = RDFDataMgr.loadModel(f);
    for (String kind : new String[]{"OWL","OWLMini"}) {
      Reasoner r = kind.equals("OWL") ? ReasonerRegistry.getOWLReasoner() : ReasonerRegistry.getOWLMiniReasoner();
      InfModel inf = ModelFactory.createInfModel(r, m); ValidityReport v = inf.validate();
      StringBuilder sb=new StringBuilder(); for (Iterator<ValidityReport.Report> it=v.getReports(); it.hasNext();) { sb.append(" [").append(it.next().getType()).append("]"); }
      System.out.println(f.replaceAll(".*/","")+" "+kind+" -> "+(v.isValid()?"valid":"INVALID")+sb);
    } } } }
