import org.eclipse.rdf4j.model.datatypes.XMLDatatypeUtil; import org.eclipse.rdf4j.model.vocabulary.XSD; import org.eclipse.rdf4j.model.IRI;
import org.eclipse.rdf4j.model.impl.SimpleValueFactory; import java.nio.file.*;
public class ValsRdf4j { public static void main(String[] a) throws Exception {
 System.out.println("# RDF4J model 5.1.4 XMLDatatypeUtil");
 var vf=SimpleValueFactory.getInstance();
 for (String l: Files.readAllLines(Paths.get(a[0]))) { if (l.isEmpty()||l.startsWith("#")||l.startsWith("xp|")) continue;
  int i=l.indexOf('|'); String t=l.substring(0,i), lex=l.substring(i+1); IRI dt=vf.createIRI("http://www.w3.org/2001/XMLSchema#"+t);
  boolean ok=XMLDatatypeUtil.isValidValue(lex,dt); String n; try{ n=XMLDatatypeUtil.normalize(lex,dt);}catch(Exception e){n="ERROR "+e.getClass().getSimpleName();}
  System.out.println(l+" => valid="+ok+" normalized="+n); }}}
