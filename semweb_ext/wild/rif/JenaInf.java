import org.apache.jena.rdf.model.*;
import org.apache.jena.reasoner.rulesys.*;
import java.util.*;
public class JenaInf { public static void main(String[] a) throws Exception {
 String mode=a[0];
 Model m=ModelFactory.createDefaultModel();
 m.add(m.createResource("http://example.org/s"), m.createProperty("http://example.org/a"), m.createTypedLiteral(1));
 String r="@prefix ex: <http://example.org/>.\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n[r: (ex:s ex:a ?x) sum(?x,1,?y) -> (ex:s ex:a ?y)]";
 GenericRuleReasoner g=new GenericRuleReasoner(Rule.parseRules(r)); g.setMode(mode.equals("fwd")?GenericRuleReasoner.FORWARD_RETE:GenericRuleReasoner.BACKWARD);
 InfModel inf=ModelFactory.createInfModel(g,m);
 long t=System.currentTimeMillis();
 if(mode.equals("fwd")){ inf.prepare(); System.out.println("prepare() returned after ms: "+(System.currentTimeMillis()-t)); }
 else System.out.println("backward ask a(3): "+inf.contains(inf.createResource("http://example.org/s"), inf.createProperty("http://example.org/a"), inf.createTypedLiteral(3)));
}}
