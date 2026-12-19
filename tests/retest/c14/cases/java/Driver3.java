import com.janeirodigital.shapetrees.core.contentloaders.*;
import com.janeirodigital.shapetrees.core.enums.ShapeTreeResourceType;
import com.janeirodigital.shapetrees.core.exceptions.ShapeTreeException;
import com.janeirodigital.shapetrees.core.resources.*;
import com.janeirodigital.shapetrees.core.validation.*;
import java.net.URL;
import java.util.*;

public class Driver3 {
    static Map<String,String> docs = new LinkedHashMap<>();   // shape tree + shex documents, and the in-memory "server"
    static Map<String,String> store = new LinkedHashMap<>();
    static List<String> log = new ArrayList<>();
    static final String NS = "http://www.w3.org/ns/shapetrees#";
    static final String PFX = "@prefix st: <" + NS + "> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . @prefix ldp: <http://www.w3.org/ns/ldp#> .\n";

    static ResourceAttributes ttl() { return new ResourceAttributes("Content-Type", "text/turtle"); }

    static class Mem implements ResourceAccessor {
        public InstanceResource getResource(ShapeTreeContext c, URL u) throws ShapeTreeException {
            String s = u.toString();
            boolean exists = store.containsKey(s);
            ShapeTreeResourceType t = s.endsWith("/") ? ShapeTreeResourceType.CONTAINER : (s.endsWith(".shapetree") ? ShapeTreeResourceType.RESOURCE : (s.endsWith(".bin") ? ShapeTreeResourceType.NON_RDF : ShapeTreeResourceType.RESOURCE));
            String name = s.replaceAll("/$", ""); name = name.substring(name.lastIndexOf('/') + 1);
            try {
                if (s.endsWith(".shapetree")) {
                    URL managed = new URL(s.substring(0, s.length() - ".shapetree".length()));
                    return exists ? new ManagerResource(u, ShapeTreeResourceType.RESOURCE, ttl(), store.get(s), name, true, managed)
                                  : new MissingManagerResource(u, ShapeTreeResourceType.RESOURCE, ttl(), "", name, managed);
                }
                Optional<URL> mgr = Optional.of(new URL(s + ".shapetree"));
                return exists ? new ManageableResource(u, t, t == ShapeTreeResourceType.NON_RDF ? new ResourceAttributes("Content-Type", "application/octet-stream") : ttl(), store.get(s), name, true, mgr)
                              : new MissingManageableResource(u, t, ttl(), "", name, mgr);
            } catch (Exception e) { throw new ShapeTreeException(500, e.toString()); }
        }
        public InstanceResource createResource(ShapeTreeContext c, URL u, ResourceAttributes h, String body, String ct) throws ShapeTreeException {
            log.add("CREATE " + u); store.put(u.toString(), body); return getResource(c, u);
        }
        public DocumentResponse updateResource(ShapeTreeContext c, InstanceResource r, String body) {
            log.add("UPDATE " + r.getUrl()); store.put(r.getUrl().toString(), body); return new DocumentResponse(ttl(), "ok", 204);
        }
        public DocumentResponse deleteResource(ShapeTreeContext c, InstanceResource r) {
            log.add("DELETE " + r.getUrl()); store.remove(r.getUrl().toString()); return new DocumentResponse(ttl(), "ok", 204);
        }
    }

    static class Req implements ShapeTreeRequest {
        String method, body, ct = "text/turtle"; URL url; ShapeTreeResourceType type = ShapeTreeResourceType.RESOURCE;
        Req(String m, String u, String b) throws Exception { method = m; url = new URL(u); body = b; }
        public String getMethod() { return method; }
        public URL getUrl() { return url; }
        public ResourceAttributes getHeaders() { return new ResourceAttributes(); }
        public ResourceAttributes getLinkHeaders() { return new ResourceAttributes(); }
        public List<String> getHeaderValues(String h) { return new ArrayList<>(); }
        public String getHeaderValue(String h) { return null; }
        public String getBody() { return body; }
        public String getContentType() { return ct; }
        public ShapeTreeResourceType getResourceType() { return type; }
        public void setResourceType(ShapeTreeResourceType t) { type = t; }
    }

    static String res(ValidationResult r) { return "valid=" + r.isValid() + (r.getMessage() == null ? "" : " message=" + r.getMessage()); }

    static void dump(String title) {
        System.out.println("--- " + title);
        for (String l : log) System.out.println("  request: " + l);
        log.clear();
        for (Map.Entry<String,String> e : store.entrySet()) if (e.getKey().endsWith(".shapetree")) {
            System.out.println("  manager " + e.getKey() + " :");
            java.util.regex.Matcher m = java.util.regex.Pattern.compile("(\\S+?)>? (?:@)?st:assigns <?([^>;\\s]+)>?").matcher(e.getValue());
            int n = 0;
            while (m.find()) { n++; System.out.println("      assignment " + m.group(1) + " assigns " + m.group(2)); }
            System.out.println("      (" + n + " assignment(s) in this manager)");
        }
    }

    static void reset() { ShapeTreeFactory.getLocalShapeTreeCache().clear(); ShapeTreeResource.clearCache(); store.clear(); log.clear(); }

    static String managerOne(String id, String tree, String managed) {
        return PFX + "<" + id + "> a st:Manager ; st:hasAssignment <" + id + "#a1> .\n<" + id + "#a1> a st:Assignment ; st:assigns <" + tree + "> ; st:manages <" + managed + "> ; st:hasRootAssignment <" + id + "#a1> .\n";
    }

    public static void main(String[] a) throws Exception {
        DocumentLoaderManager.setLoader(url -> {
            String b = docs.get(url.toString());
            return b == null ? new DocumentResponse(ttl(), "", 404) : new DocumentResponse(ttl(), b, 200);
        });
        ShapeTreeContext ctx = new ShapeTreeContext(null);
        Mem acc = new Mem();
        docs.put("http://ex/t", PFX
            + "<#Root> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#File> .\n"
            + "<#File> a st:ShapeTree ; st:expectsType st:Resource .\n"
            + "<#Other> a st:ShapeTree ; st:expectsType st:Resource .\n");
        reset();
        store.put("http://ex/data/", PFX + "<http://ex/data/> a ldp:Container ; ldp:contains <http://ex/data/f.ttl> .\n");
        store.put("http://ex/data/f.ttl", "<http://ex/data/f.ttl> <http://ex/p> 1 .\n");
        String f = "http://ex/data/f.ttl.shapetree";
        // f.ttl was planted separately (section 3.2): its only assignment is its own root assignment, tree Other
        store.put(f, PFX + "<" + f + "> a st:Manager ; st:hasAssignment <" + f + "#own> .\n"
            + "<" + f + "#own> a st:Assignment ; st:assigns <http://ex/t#Other> ; st:manages <http://ex/data/f.ttl> ; st:hasRootAssignment <" + f + "#own> .\n");
        String mu = "http://ex/data/.shapetree";
        store.put(mu, managerOne(mu, "http://ex/t#Root", "http://ex/data/"));
        System.out.println("state before: /data/ has root assignment a1 (tree Root); /data/f.ttl was planted separately (own root assignment, tree Other); it has no assignment whose root is a1");
        ManageableInstance inst = ManageableInstance.getInstance(acc, ctx, new URL(mu));
        try {
            ValidationResult u = ShapeTreeRequestProcessor.updateManager(acc, inst, new Req("DELETE", mu, null));
            System.out.println("unplant root assignment a1 at /data/: " + res(u));
        } catch (ShapeTreeException e) { System.out.println("unplant root assignment a1 at /data/: ShapeTreeException status=" + e.getStatusCode() + " " + e.getMessage()); }
        catch (Exception e) { System.out.println("unplant root assignment a1 at /data/: " + e); }
        dump("after unplant");
        System.out.println("store keys: " + store.keySet());
    }
}
