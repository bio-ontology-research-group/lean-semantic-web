// Run one case with Titanium JSON-LD 1.7.0. Usage: java -cp <jars>:. RunTitanium <case-dir>
import com.apicatalog.jsonld.JsonLd;
import com.apicatalog.jsonld.JsonLdError;
import com.apicatalog.jsonld.JsonLdOptions;
import com.apicatalog.jsonld.JsonLdVersion;
import com.apicatalog.jsonld.document.Document;
import com.apicatalog.jsonld.document.JsonDocument;
import com.apicatalog.jsonld.document.RdfDocument;
import com.apicatalog.jsonld.loader.DocumentLoader;
import jakarta.json.*;
import jakarta.json.stream.JsonGenerator;
import java.io.*;
import java.net.URI;
import java.nio.file.*;
import java.util.*;

public class RunTitanium {
    static Path dir;
    static JsonObject c;

    static JsonDocument doc(String f, String url) throws Exception {
        JsonDocument d = JsonDocument.of(new StringReader(Files.readString(dir.resolve(f))));
        if (url != null) d.setDocumentUrl(URI.create(url));
        return d;
    }

    static String term(String t) {
        if (t == null) return null;
        if (t.startsWith("_:")) return t;
        return "<" + t + ">";
    }

    static String esc(String s) {
        return s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n").replace("\r", "\\r");
    }

    public static void main(String[] a) throws Exception {
        dir = Paths.get(a[0]);
        c = Json.createReader(new StringReader(Files.readString(dir.resolve("case.json")))).readObject();
        JsonObject docs = c.containsKey("docs") ? c.getJsonObject("docs") : JsonValue.EMPTY_JSON_OBJECT;
        DocumentLoader loader = (url, o) -> {
            String f = docs.containsKey(url.toString()) ? docs.getString(url.toString()) : null;
            if (f == null) throw new JsonLdError(com.apicatalog.jsonld.JsonLdErrorCode.LOADING_DOCUMENT_FAILED, "no document for " + url);
            try { return doc(f, url.toString()); } catch (Exception e) { throw new JsonLdError(com.apicatalog.jsonld.JsonLdErrorCode.LOADING_DOCUMENT_FAILED, e.getMessage()); }
        };
        JsonLdOptions opts = new JsonLdOptions();
        opts.setDocumentLoader(loader);
        String base = c.containsKey("base") ? c.getString("base") : null;
        if (base != null) opts.setBase(URI.create(base));
        JsonObject o = c.containsKey("options") ? c.getJsonObject("options") : JsonValue.EMPTY_JSON_OBJECT;
        if (o.containsKey("useNativeTypes")) opts.setUseNativeTypes(o.getBoolean("useNativeTypes"));
        if (o.containsKey("compactArrays")) opts.setCompactArrays(o.getBoolean("compactArrays"));
        if (o.containsKey("processingMode")) opts.setProcessingMode("json-ld-1.0".equals(o.getString("processingMode")) ? JsonLdVersion.V1_0 : JsonLdVersion.V1_1);
        if (o.containsKey("rdfDirection")) opts.setRdfDirection(JsonLdOptions.RdfDirection.valueOf(o.getString("rdfDirection").toUpperCase().replace("-", "_")));
        String op = c.getString("op");
        try {
            JsonStructure out = null;
            switch (op) {
                case "expand": out = JsonLd.expand(doc(c.getString("input"), base)).options(opts).get(); break;
                case "compact": out = JsonLd.compact(doc(c.getString("input"), base), doc(c.getString("context"), null)).options(opts).get(); break;
                case "flatten": {
                    var api = JsonLd.flatten(doc(c.getString("input"), base)).options(opts);
                    if (c.containsKey("context")) api.context(doc(c.getString("context"), null));
                    out = api.get(); break;
                }
                case "frame": out = JsonLd.frame(doc(c.getString("input"), base), doc(c.getString("frame"), null)).options(opts).get(); break;
                case "fromRdf": out = JsonLd.fromRdf(RdfDocument.of(new ByteArrayInputStream(Files.readAllBytes(dir.resolve(c.getString("input")))))).options(opts).get(); break;
                case "toRdf": {
                    List<String> lines = new ArrayList<>();
                    JsonLd.toRdf(doc(c.getString("input"), base)).options(opts).provide((s, p, ob, dt, lang, dirn, g) -> {
                        String obj;
                        if (dt == null && lang == null) obj = term(ob);
                        else if (lang != null) obj = "\"" + esc(ob) + "\"@" + lang;
                        else obj = "\"" + esc(ob) + "\"" + ("http://www.w3.org/2001/XMLSchema#string".equals(dt) ? "" : "^^<" + dt + ">");
                        lines.add(term(s) + " " + term(p) + " " + obj + (g == null ? "" : " " + term(g)) + " .");
                        return null;
                    });
                    Collections.sort(lines);
                    for (String l : lines) System.out.println(l);
                    return;
                }
            }
            StringWriter sw = new StringWriter();
            Map<String, Object> cfg = new HashMap<>();
            cfg.put(JsonGenerator.PRETTY_PRINTING, true);
            Json.createWriterFactory(cfg).createWriter(sw).write(out);
            System.out.println(sw.toString().trim());
        } catch (JsonLdError e) {
            System.out.println("ERROR: " + e.getCode() + " " + e.getMessage());
        }
    }
}
