import org.eclipse.rdf4j.repository.sail.SailRepository; import org.eclipse.rdf4j.sail.memory.MemoryStore;
import org.eclipse.rdf4j.repository.RepositoryConnection; import org.eclipse.rdf4j.rio.RDFFormat;
import org.eclipse.rdf4j.query.*; import org.eclipse.rdf4j.repository.RepositoryResult; import org.eclipse.rdf4j.model.*; import java.io.File;
public class Lang { public static void main(String[] a) throws Exception {
 for (String[] fm : new String[][]{{"../lang/lang.nt","nt"},{"../lang/lang.ttl","ttl"}}) {
  SailRepository r=new SailRepository(new MemoryStore()); r.init();
  try(RepositoryConnection c=r.getConnection()){
   c.add(new File(fm[0]), fm[1].equals("nt")?RDFFormat.NTRIPLES:RDFFormat.TURTLE);
   System.out.println("RDF4J "+"5.1.4"+" "+fm[1]+" size="+c.size());
   try(RepositoryResult<Statement> rs=c.getStatements(null,null,null)){ while(rs.hasNext()){ Literal l=(Literal)rs.next().getObject(); System.out.println("  lang="+l.getLanguage().orElse("-")); } }
   System.out.println("  ASK @EN: "+c.prepareBooleanQuery("ASK {?s ?p \"a\"@EN}").evaluate());
   System.out.println("  ASK @en: "+c.prepareBooleanQuery("ASK {?s ?p \"a\"@en}").evaluate());
  } r.shutDown(); }}}
