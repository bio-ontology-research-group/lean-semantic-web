import com.janeirodigital.shapetrees.core.contentloaders.*;
import com.janeirodigital.shapetrees.core.enums.ShapeTreeResourceType;
import com.janeirodigital.shapetrees.core.exceptions.ShapeTreeException;
import com.janeirodigital.shapetrees.core.resources.*;
import com.janeirodigital.shapetrees.core.validation.*;
import org.apache.jena.graph.Graph;
import org.apache.jena.rdf.model.*;
import java.io.StringReader;
import java.net.URL;
import java.util.*;

public class Driver {
    static Map<String,String> docs = new HashMap<>();
    static final String ST = "@prefix st: <http://www.w3.org/ns/shapetrees#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n";

    static void reset() { ShapeTreeFactory.getLocalShapeTreeCache().clear(); ShapeTreeResource.clearCache(); SchemaCache.initializeCache(); }

    static Graph graph(String ttl) {
        Model m = ModelFactory.createDefaultModel();
        m.read(new StringReader(ttl), "http://ex/res", "TTL");
        return m.getGraph();
    }
    static String show(ValidationResult r) {
        return "valid=" + r.isValid()
            + " validating=" + (r.getValidatingShapeTree() == null ? null : r.getValidatingShapeTree().getId())
            + " matching=" + (r.getMatchingShapeTree() == null ? null : r.getMatchingShapeTree().getId())
            + " focus=" + r.getMatchingFocusNode()
            + (r.getMessage() == null ? "" : " msg=" + r.getMessage().split("\n")[0]);
    }
    static ShapeTree tree(String u) throws Exception { return ShapeTreeFactory.getShapeTree(new URL(u)); }

    public static void main(String[] a) throws Exception {
        DocumentLoaderManager.setLoader(url -> {
            String b = docs.get(url.toString());
            ResourceAttributes at = new ResourceAttributes("Content-Type", "text/turtle");
            return b == null ? new DocumentResponse(at, "", 404) : new DocumentResponse(at, b, 200);
        });
        String which = a[0];
        if (which.equals("O10")) {
            docs.put("http://ex/t", ST + "<#Empty> a st:ShapeTree ; st:expectsType st:Container .\n"
                + "<#ReservedLike> a st:ShapeTree ; st:expectsType st:Container ; st:contains <http://ex/t#File> .\n"
                + "<#File> a st:ShapeTree ; st:expectsType st:Resource .\n");
            reset();
            ShapeTree empty = tree("http://ex/t#Empty");
            System.out.println("ST has no st:contains; contained resource is a plain RDF file");
            System.out.println("validateContainedResource -> " + show(empty.validateContainedResource("a.ttl", ShapeTreeResourceType.RESOURCE, Collections.emptyList(), graph("<http://ex/res> <http://ex/p> 1 ."), Collections.emptyList())));
            System.out.println("same, resource is a NON_RDF file -> " + show(empty.validateContainedResource("a.bin", ShapeTreeResourceType.NON_RDF, Collections.emptyList(), null, Collections.emptyList())));
            System.out.println("same, a sub-container -> " + show(empty.validateContainedResource("c/", ShapeTreeResourceType.CONTAINER, Collections.emptyList(), null, Collections.emptyList())));
            // with explicit target tree that is not in contains
            System.out.println("TST given (File) but ST has empty contains -> " + show(empty.validateContainedResource("a.ttl", ShapeTreeResourceType.RESOURCE, List.of(new URL("http://ex/t#File")), graph("<http://ex/res> <http://ex/p> 1 ."), Collections.emptyList())));
            ShapeTree rl = tree("http://ex/t#ReservedLike");
            System.out.println("control: ST contains File, contained resource RDF -> " + show(rl.validateContainedResource("a.ttl", ShapeTreeResourceType.RESOURCE, Collections.emptyList(), graph("<http://ex/res> <http://ex/p> 1 ."), Collections.emptyList())));
        } else if (which.equals("O3")) {
            // two matching trees; order in document swapped
            for (int variant = 0; variant < 3; variant++) {
                String pref = "";
                String c;
                if (variant == 0) c = "<#P> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#A>, <#B> .\n";
                else if (variant == 1) c = "<#P> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#B>, <#A> .\n";
                else c = "<#P> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#A>, <#B>, <#L> .\n";
                docs.put("http://ex/t", ST + c
                    + "<#A> a st:ShapeTree ; st:expectsType st:Resource .\n"
                    + "<#B> a st:ShapeTree ; st:expectsType st:Resource .\n"
                    + "<#L> a st:ShapeTree ; st:expectsType st:Resource ; rdfs:label \"a.ttl\" .\n");
                reset();
                ShapeTree p = tree("http://ex/t#P");
                System.out.println("variant " + variant + " contains order " + p.getContains());
                System.out.println("  -> " + show(p.validateContainedResource("a.ttl", ShapeTreeResourceType.RESOURCE, Collections.emptyList(), graph("<http://ex/res> <http://ex/p> 1 ."), Collections.emptyList())));
            }
        } else if (which.equals("O18")) {
            docs.put("http://ex/shex/S", "PREFIX ex: <http://ex/>\n<http://ex/shex/S> { ex:p . }\n");
            docs.put("http://ex/t", ST + "<#R> a st:ShapeTree ; st:expectsType st:Resource ; st:shape <http://ex/shex/S> .\n");
            reset();
            ShapeTree r = tree("http://ex/t#R");
            String[][] cases = {
                {"no node has ex:p (zero conforming nodes)", "<http://ex/a> <http://ex/q> 1 ."},
                {"one node has ex:p (one conforming node)", "<http://ex/a> <http://ex/p> 1 ."},
                {"two nodes have ex:p (two conforming nodes)", "<http://ex/a> <http://ex/p> 1 . <http://ex/b> <http://ex/p> 2 ."},
            };
            for (String[] c : cases)
                System.out.println(c[0] + " -> " + show(r.validateResource("a.ttl", ShapeTreeResourceType.RESOURCE, graph(c[1]), null)));
        }
    }
}
