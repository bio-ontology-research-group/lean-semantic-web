import org.eclipse.rdf4j.repository.sail.SailRepository;
import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.repository.RepositoryConnection;
import org.eclipse.rdf4j.rio.RDFFormat;
import org.eclipse.rdf4j.query.resultio.text.tsv.SPARQLResultsTSVWriter;
import java.io.*;
public class TsvRdf4j { public static void main(String[] a) throws Exception {
  SailRepository r=new SailRepository(new MemoryStore()); r.init();
  try(RepositoryConnection c=r.getConnection()){
    c.add(new File(a[0]), "http://example.org/base/", RDFFormat.TURTLE);
    String q=new String(java.nio.file.Files.readAllBytes(new File(a[1]).toPath()));
    c.prepareTupleQuery(q).evaluate(new SPARQLResultsTSVWriter(System.out)); }
  r.shutDown(); } }
