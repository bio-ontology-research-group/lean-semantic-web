import org.eclipse.rdf4j.sail.shacl.*; import org.eclipse.rdf4j.repository.sail.*; import org.eclipse.rdf4j.repository.*; import org.eclipse.rdf4j.sail.memory.*; import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.vocabulary.RDF4J; import org.eclipse.rdf4j.model.*; import java.io.*;
public class R4 { public static void main(String[] a) throws Exception {
 try { ShaclSail sail=new ShaclSail(new MemoryStore()); sail.setLogValidationViolations(false); SailRepository repo=new SailRepository(sail); repo.init();
  try (RepositoryConnection c=repo.getConnection()) {
   c.begin(ShaclSail.TransactionSettings.ValidationApproach.Disabled); c.add(new File(a[1]),"http://example.org/base/",RDFFormat.TURTLE); c.commit();
   try { c.begin(); c.add(new File(a[0]),"http://example.org/base/",RDFFormat.TURTLE,RDF4J.SHACL_SHAPE_GRAPH); c.commit(); System.out.println("conforms=true"); }
   catch (Exception e) { Throwable t=e; for(int i=0;i<10&&t!=null&&!(t instanceof ShaclSailValidationException);i++) t=t.getCause();
     if (t!=null) { System.out.println("conforms=false"); Model m=((ShaclSailValidationException)t).validationReportAsModel(); for (Statement s: m) { String l=s.getPredicate().getLocalName(); if (l.equals("value")||l.equals("sourceConstraintComponent")||l.equals("focusNode")) System.out.println(" "+l+" "+s.getObject()); } }
     else { Throwable q=e; StringBuilder sb=new StringBuilder(); while(q!=null){sb.append(q.getClass().getName()+" | ");q=q.getCause();} System.out.println("ERROR "+sb); }
     try{c.rollback();}catch(Exception x){} }
  }} catch (Throwable t) { System.out.println("ERROR "+t.getClass().getName()+": "+t.getMessage()); }
 System.exit(0);
}}
