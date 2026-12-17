import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.rio.helpers.*;
import org.eclipse.rdf4j.model.*;
import java.io.*; import java.util.*;
public class RioDump { public static void main(String[] a) throws Exception {
  RDFParser p=Rio.createParser(RDFFormat.TURTLE); List<Statement> st=new ArrayList<>(); p.setRDFHandler(new StatementCollector(st));
  p.parse(new FileInputStream(a[0]),"http://example.org/data/");
  for (Statement s: st) if (s.toString().contains(a[1])) System.out.println(s);
  System.out.println("default namespaces setting: "+new ParserConfig().get(BasicParserSettings.NAMESPACES).size()+" prefixes");
}}
