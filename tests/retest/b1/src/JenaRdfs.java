import org.apache.jena.rdf.model.*; import org.apache.jena.reasoner.*; import org.apache.jena.reasoner.rulesys.RDFSRuleReasonerFactory; import org.apache.jena.vocabulary.ReasonerVocabulary; import org.apache.jena.riot.RDFDataMgr; import java.util.*;
public class JenaRdfs { public static void main(String[] a) throws Exception {
 Model data=RDFDataMgr.loadModel(a[0]);
 Resource conf=ModelFactory.createDefaultModel().createResource().addProperty(ReasonerVocabulary.PROPsetRDFSLevel, a[1]);
 Reasoner r=RDFSRuleReasonerFactory.theInstance().create(conf);
 InfModel inf=ModelFactory.createInfModel(r,data);
 List<String> l=new ArrayList<>(); StmtIterator it=inf.listStatements(); while(it.hasNext()){Statement s=it.next(); String x=s.getSubject()+" "+s.getPredicate()+" "+s.getObject(); if(x.contains("example.org")) l.add(x);} Collections.sort(l); l.forEach(System.out::println);}}
