import net.trustyuri.rdf.*;
import org.eclipse.rdf4j.model.*;
import org.eclipse.rdf4j.model.impl.SimpleValueFactory;
import org.eclipse.rdf4j.model.vocabulary.XSD;
import java.util.*;
public class TrustyOrder {
  public static void main(String[] a) {
    ValueFactory f = SimpleValueFactory.getInstance();
    IRI g=f.createIRI("http://ex/g"), s=f.createIRI("http://ex/s"), p=f.createIRI("http://ex/p");
    String which = a[0];
    List<Statement> st = new ArrayList<>();
    if (which.equals("O13")) {
      st.add(f.createStatement(s,p,f.createLiteral("a","en"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a",XSD.INT),g));
      st.add(f.createStatement(s,p,f.createLiteral("a"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a",XSD.STRING),g));
    } else {
      st.add(f.createStatement(s,p,f.createLiteral("a","EN"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a","en"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a","de-DE"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a","de-de"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a","Fr"),g));
      st.add(f.createStatement(s,p,f.createLiteral("a","de"),g));
    }
    for (Statement x : st) System.out.println("input: "+x.getObject());
    System.out.println("--- digest string (sorted, duplicates removed) ---");
    System.out.print(RdfHasher.getDigestString(new ArrayList<>(st)).replace("\n","\\n\n"));
  }
}
