// Run the JSON-LD framing test suite with Titanium JSON-LD 1.7.0.
// Usage: java -cp <jars>:. SuiteTitanium <tests-dir> <manifest> > results.json   (no network: local loader)
import com.apicatalog.jsonld.*;
import com.apicatalog.jsonld.document.JsonDocument;
import com.apicatalog.jsonld.loader.DocumentLoader;
import jakarta.json.*;
import jakarta.json.stream.JsonGenerator;
import java.io.*;
import java.net.URI;
import java.nio.file.*;
import java.util.*;

public class SuiteTitanium {
    public static void main(String[] a) throws Exception {
        Path dir = Paths.get(a[0]);
        JsonObject m = Json.createReader(new StringReader(Files.readString(Paths.get(a[1])))).readObject();
        String base = m.getString("baseIri");
        DocumentLoader loader = (url, o) -> {
            String u = url.toString();
            if (!u.startsWith(base)) throw new JsonLdError(JsonLdErrorCode.LOADING_DOCUMENT_FAILED, "no document for " + u);
            try { JsonDocument d = JsonDocument.of(new StringReader(Files.readString(dir.resolve(u.substring(base.length()))))); d.setDocumentUrl(url); return d; }
            catch (Exception e) { throw new JsonLdError(JsonLdErrorCode.LOADING_DOCUMENT_FAILED, e.getMessage()); }
        };
        JsonObjectBuilder res = Json.createObjectBuilder();
        for (JsonValue tv : m.getJsonArray("sequence")) {
            JsonObject t = tv.asJsonObject();
            JsonObject o = t.containsKey("option") ? t.getJsonObject("option") : JsonValue.EMPTY_JSON_OBJECT;
            JsonLdOptions opts = new JsonLdOptions();
            opts.setDocumentLoader(loader);
            if (!o.containsKey("noBase")) opts.setBase(URI.create(base + t.getString("input")));
            if (o.containsKey("embed")) opts.setEmbed(JsonLdEmbed.valueOf(o.getString("embed").substring(1).toUpperCase()));
            if (o.containsKey("processingMode")) opts.setProcessingMode("json-ld-1.0".equals(o.getString("processingMode")) ? JsonLdVersion.V1_0 : JsonLdVersion.V1_1);
            if (o.containsKey("omitGraph")) opts.setOmitGraph(o.getBoolean("omitGraph"));
            if (o.containsKey("ordered")) opts.setOrdered(o.getBoolean("ordered"));
            if (o.containsKey("explicit")) opts.setExplicit(o.getBoolean("explicit"));
            if (o.containsKey("requireAll")) opts.setRequiredAll(o.getBoolean("requireAll"));
            if (o.containsKey("compactToRelative")) opts.setCompactToRelative(o.getBoolean("compactToRelative"));
            if (o.containsKey("omitDefault")) opts.setOmitDefault(o.getBoolean("omitDefault"));
            try {
                JsonDocument in = JsonDocument.of(new StringReader(Files.readString(dir.resolve(t.getString("input")))));
                in.setDocumentUrl(URI.create(base + t.getString("input")));
                JsonDocument fr = JsonDocument.of(new StringReader(Files.readString(dir.resolve(t.getString("frame")))));
                fr.setDocumentUrl(URI.create(base + t.getString("frame")));
                JsonObject out = o.containsKey("byUrl") ? JsonLd.frame(URI.create(base + t.getString("input")), URI.create(base + t.getString("frame"))).options(opts).get()
                                                         : JsonLd.frame(in, fr).options(opts).get();
                res.add(t.getString("@id"), Json.createObjectBuilder().add("out", out));
            } catch (JsonLdError e) {
                res.add(t.getString("@id"), Json.createObjectBuilder().add("error", e.getCode().toMessage()).add("message", String.valueOf(e.getMessage())));
            } catch (Throwable e) {
                res.add(t.getString("@id"), Json.createObjectBuilder().add("error", e.getClass().getName()).add("message", String.valueOf(e.getMessage())));
            }
        }
        Map<String, Object> cfg = new HashMap<>(); cfg.put(JsonGenerator.PRETTY_PRINTING, true);
        StringWriter sw = new StringWriter();
        Json.createWriterFactory(cfg).createWriter(sw).write(res.build());
        System.out.println(sw.toString().trim());
    }
}
