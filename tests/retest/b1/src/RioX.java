import org.eclipse.rdf4j.rio.*; import org.eclipse.rdf4j.model.*; import org.eclipse.rdf4j.rio.helpers.*; import java.io.*; import java.util.*;
public class RioX { public static void main(String[] a) throws Exception { List<String> l=new ArrayList<>();
 RDFParser p=Rio.createParser(RDFFormat.RDFXML); p.setRDFHandler(new AbstractRDFHandler(){ public void handleStatement(Statement s){ l.add(s.getSubject()+" "+s.getPredicate()+" "+s.getObject()); }});
 try(InputStream in=new FileInputStream(a[0])){ p.parse(in,"http://base.example/doc"); } Collections.sort(l); l.forEach(System.out::println);}}
