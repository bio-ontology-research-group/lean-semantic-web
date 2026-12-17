import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.repository.*;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.sail.inferencer.fc.SchemaCachingRDFSInferencer;
import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.model.*;
import java.io.*;
public class Rdfs4j { public static void main(String[] a) throws Exception {
 SailRepository r = new SailRepository(new SchemaCachingRDFSInferencer(new MemoryStore())); r.init();
 try (RepositoryConnection c = r.getConnection()) {
  c.add(new File(a[0]), "http://base/", RDFFormat.TURTLE);
  try (RepositoryResult<Statement> res = c.getStatements(null,null,null,true)) {
   java.util.List<String> l=new java.util.ArrayList<>(); for (Statement s: res) { String x=s.getSubject()+" "+s.getPredicate()+" "+s.getObject(); if (x.contains("example.org")) l.add(x);} java.util.Collections.sort(l); l.forEach(System.out::println);
  }}}}
