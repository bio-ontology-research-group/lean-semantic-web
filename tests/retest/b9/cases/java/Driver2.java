import com.janeirodigital.shapetrees.core.contentloaders.*;
import com.janeirodigital.shapetrees.core.enums.ShapeTreeResourceType;
import com.janeirodigital.shapetrees.core.exceptions.ShapeTreeException;
import com.janeirodigital.shapetrees.core.resources.*;
import com.janeirodigital.shapetrees.core.validation.*;
import java.net.URL;
import java.util.*;

public class Driver2 {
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
        String which = a[0];
        docs.put("http://ex/t", PFX
            + "<#Root> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#Sub>, <#File> .\n"
            + "<#Sub> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#File> .\n"
            + "<#File> a st:ShapeTree ; st:expectsType st:Resource .\n"
            + "<#X> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#T1> .\n"
            + "<#Y> a st:ShapeTree ; st:expectsType st:Container ; st:contains <#T2> .\n"
            + "<#T1> a st:ShapeTree ; st:expectsType st:Resource ; st:shape <http://ex/shex/P> .\n"
            + "<#T2> a st:ShapeTree ; st:expectsType st:Resource ; st:shape <http://ex/shex/Q> .\n");
        docs.put("http://ex/shex/P", "PREFIX ex: <http://ex/>\n<http://ex/shex/P> { ex:p . }\n");
        docs.put("http://ex/shex/Q", "PREFIX ex: <http://ex/>\n<http://ex/shex/Q> { ex:q . }\n");

        if (which.equals("plant-unplant")) {
            reset();
            store.put("http://ex/data/", PFX + "<http://ex/data/> a ldp:Container ; ldp:contains <http://ex/data/sub/>, <http://ex/data/f.ttl> .\n");
            store.put("http://ex/data/sub/", PFX + "<http://ex/data/sub/> a ldp:Container ; ldp:contains <http://ex/data/sub/g.ttl> .\n");
            store.put("http://ex/data/f.ttl", "<http://ex/data/f.ttl> <http://ex/p> 1 .\n");
            store.put("http://ex/data/sub/g.ttl", "<http://ex/data/sub/g.ttl> <http://ex/p> 2 .\n");
            String mu = "http://ex/data/.shapetree";
            ManageableInstance inst = ManageableInstance.getInstance(acc, ctx, new URL(mu));
            String sent = managerOne(mu, "http://ex/t#Root", "http://ex/data/");
            System.out.println("PLANT request body (one assignment, the root assignment):\n" + sent);
            ValidationResult r = ShapeTreeRequestProcessor.updateManager(acc, inst, new Req("PUT", mu, sent));
            System.out.println("plant result: " + res(r));
            dump("after plant");
            // The processor stores Graph.toString() (not Turtle), so re-seed Turtle managers as a real server would hold them
            store.put(mu, sent);
            store.put("http://ex/data/sub/.shapetree", PFX + "<http://ex/data/sub/.shapetree> a st:Manager ; st:hasAssignment <http://ex/data/sub/.shapetree#s1> .\n<http://ex/data/sub/.shapetree#s1> a st:Assignment ; st:assigns <http://ex/t#Sub> ; st:manages <http://ex/data/sub/> ; st:hasRootAssignment <http://ex/data/.shapetree#a1> .\n");
            System.out.println("(re-seeded Turtle managers: root assignment a1 on /data/, non-root assignment s1 on /data/sub/)");
            // unplant of a non-root assignment: delete the manager of the sub container
            String sub = "http://ex/data/sub/.shapetree";
            ManageableInstance subInst = ManageableInstance.getInstance(acc, ctx, new URL(sub));
            try {
                ValidationResult u = ShapeTreeRequestProcessor.updateManager(acc, subInst, new Req("DELETE", sub, null));
                System.out.println("unplant at non-root (DELETE sub manager): " + res(u));
            } catch (ShapeTreeException e) { System.out.println("unplant at non-root (DELETE sub manager): ShapeTreeException status=" + e.getStatusCode() + " " + e.getMessage()); }
            dump("after attempted non-root unplant");
        } else if (which.equals("create")) {
            reset();
            store.put("http://ex/data/", PFX + "<http://ex/data/> a ldp:Container .\n");
            String mu = "http://ex/data/.shapetree";
            store.put(mu, PFX + "<" + mu + "> a st:Manager ; st:hasAssignment <" + mu + "#a1>, <" + mu + "#a2> .\n"
                + "<" + mu + "#a1> a st:Assignment ; st:assigns <http://ex/t#X> ; st:manages <http://ex/data/> ; st:hasRootAssignment <" + mu + "#a1> .\n"
                + "<" + mu + "#a2> a st:Assignment ; st:assigns <http://ex/t#Y> ; st:manages <http://ex/data/> ; st:hasRootAssignment <" + mu + "#a2> .\n");
            ManageableInstance parent = ManageableInstance.getInstance(acc, ctx, new URL("http://ex/data/"));
            System.out.println("container /data/ has two assignments: X (st:contains T1: needs ex:p) and Y (st:contains T2: needs ex:q)");
            String[][] cases = {
                {"new file with ex:p only (matches T1 of X, not T2 of Y)", "<http://ex/data/n.ttl> <http://ex/p> 1 ."},
                {"new file with ex:q only (matches T2 of Y, not T1 of X)", "<http://ex/data/n.ttl> <http://ex/q> 1 ."},
                {"new file with ex:p and ex:q (matches both)", "<http://ex/data/n.ttl> <http://ex/p> 1 ; <http://ex/q> 2 ."},
                {"new file with neither", "<http://ex/data/n.ttl> <http://ex/r> 1 ."},
            };
            for (String[] c : cases) {
                ContainingValidationResult v = ShapeTreeRequestProcessor.validateCreate(acc, parent, parent, new Req("PUT", "http://ex/data/", c[1]), "n.ttl");
                StringBuilder sb = new StringBuilder();
                for (Map.Entry<String, ValidationResult> e : new java.util.TreeMap<String,ValidationResult>(v.getEntries().stream().collect(java.util.stream.Collectors.toMap(x -> x.getKey().getUrl().getRef(), x -> x.getValue()))).entrySet())
                    sb.append(" [assignment ").append(e.getKey()).append(": ").append(e.getValue().isValid()).append("]");
                System.out.println(c[0] + " -> overall valid=" + v.isValid() + sb);
            }
        }
    }
}
