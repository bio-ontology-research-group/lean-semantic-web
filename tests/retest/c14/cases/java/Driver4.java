import com.janeirodigital.shapetrees.core.contentloaders.*;
import com.janeirodigital.shapetrees.core.enums.ShapeTreeResourceType;
import com.janeirodigital.shapetrees.core.resources.*;
import com.janeirodigital.shapetrees.core.validation.*;
import org.apache.jena.graph.Graph;
import org.apache.jena.rdf.model.*;
import java.io.StringReader;
import java.net.URL;
import java.nio.file.*;
import java.util.*;

public class Driver4 {
    static Map<String,String> docs = new HashMap<>();
    static Graph graph(String ttl) { Model m = ModelFactory.createDefaultModel(); m.read(new StringReader(ttl), "http://ex/res", "TTL"); return m.getGraph(); }
    public static void main(String[] a) throws Exception {
        DocumentLoaderManager.setLoader(url -> {
            String b = docs.get(url.toString());
            ResourceAttributes at = new ResourceAttributes("Content-Type", "text/turtle");
            return b == null ? new DocumentResponse(at, "", 404) : new DocumentResponse(at, b, 200);
        });
        // every ex: shape accepts any node (an optional property), so only the expected type can make a validation fail
        for (String s : new String[]{"ProjectShape","MilestoneShape","TaskShape","IssueShape"})
            docs.put("http://www.example.com/ns/ex#" + s, "<http://www.example.com/ns/ex#" + s + "> { <http://ex/p> . ? }\n");
        docs.put("http://www.w3.org/ns/shapetrees", "@prefix st: <http://www.w3.org/ns/shapetrees#> .\nst:NonRDFResourceTree a st:ShapeTree ; st:expectsType st:NonRDFResource .\nst:ResourceTree a st:ShapeTree ; st:expectsType st:Resource .\nst:ContainerTree a st:ShapeTree ; st:expectsType st:Container .\n");
        for (String f : new String[]{"cases/O28-project-tree-javans.ttl","cases/O28-project-tree-issue-as-resource.ttl"}) {
            docs.put("http://ex/pt", new String(Files.readAllBytes(Paths.get(f))));
            ShapeTreeFactory.getLocalShapeTreeCache().clear(); ShapeTreeResource.clearCache(); SchemaCache.initializeCache();
            System.out.println("== " + f);
            for (String tr : new String[]{"VirtualIssueTree","VirtualTaskTree"}) {
                ShapeTree st = ShapeTreeFactory.getShapeTree(new URL("http://ex/pt#" + tr));
                ValidationResult r = st.validateResource("issue-1", ShapeTreeResourceType.RESOURCE, graph("<http://ex/res> <http://ex/p> 1 ."), null);
                System.out.println(tr + " expects " + st.getExpectedResourceType() + "; plain RDF resource issue-1 -> valid=" + r.isValid() + (r.getMessage() == null ? "" : " message=" + r.getMessage().split("\n")[0]));
            }
        }
    }
}
