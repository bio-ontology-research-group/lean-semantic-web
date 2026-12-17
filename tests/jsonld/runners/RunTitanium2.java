// Expansion only, with Titanium JSON-LD 2.0.0. Usage: java -cp <jars>:. RunTitanium2 <case-dir>
// JSON is read with Parsson and converted to java.util Map/List values.
import com.apicatalog.jsonld.JsonLd;
import com.apicatalog.jsonld.Options;
import com.apicatalog.jsonld.Document;
import com.apicatalog.jsonld.loader.DocumentLoader;
import com.apicatalog.jsonld.loader.LoaderException;
import jakarta.json.*;
import java.io.StringReader;
import java.net.URI;
import java.nio.file.*;
import java.util.*;

public class RunTitanium2 {
    static Object conv(JsonValue v) {
        switch (v.getValueType()) {
            case OBJECT: { Map<String, Object> m = new LinkedHashMap<>(); for (var e : v.asJsonObject().entrySet()) m.put(e.getKey(), conv(e.getValue())); return m; }
            case ARRAY: { List<Object> l = new ArrayList<>(); for (var x : v.asJsonArray()) l.add(conv(x)); return l; }
            case STRING: return ((JsonString) v).getString();
            case NUMBER: { JsonNumber n = (JsonNumber) v; return n.isIntegral() ? (Object) n.longValue() : (Object) n.doubleValue(); }
            case TRUE: return Boolean.TRUE;
            case FALSE: return Boolean.FALSE;
            default: return null;
        }
    }
    static Object read(Path p) throws Exception {
        return conv(Json.createReader(new StringReader(Files.readString(p))).readValue());
    }
    static String show(Object o) {
        if (o == null) return "null";
        if (o instanceof String s) return Json.createValue(s).toString();
        if (o instanceof Map<?, ?> m) { StringJoiner j = new StringJoiner(", ", "{", "}"); m.forEach((k, v) -> j.add(show(k) + ": " + show(v))); return j.toString(); }
        if (o instanceof Collection<?> c) { StringJoiner j = new StringJoiner(", ", "[", "]"); c.forEach(x -> j.add(show(x))); return j.toString(); }
        return o.toString();
    }
    @SuppressWarnings("unchecked")
    public static void main(String[] a) throws Exception {
        Path dir = Paths.get(a[0]);
        Map<String, Object> c = (Map<String, Object>) read(dir.resolve("case.json"));
        Map<String, Object> docs = (Map<String, Object>) c.getOrDefault("docs", Map.of());
        DocumentLoader loader = (url, o) -> {
            Object f = docs.get(url.toString());
            if (f == null) throw new LoaderException(url, new RuntimeException("no document for " + url));
            try { return new Document(url, read(dir.resolve((String) f)), null, null, null); }
            catch (Exception e) { throw new LoaderException(url, e); }
        };
        Options opts = Options.with(loader);
        if (c.get("base") != null) opts.base((String) c.get("base"));
        try {
            Object input = read(dir.resolve((String) c.get("input")));
            Object out = input instanceof Map ? JsonLd.expand((Map<String, ?>) input, opts) : JsonLd.expand((Collection<?>) input, opts);
            System.out.println(show(out));
        } catch (Exception e) {
            System.out.println("ERROR: " + e.getClass().getSimpleName() + " " + e.getMessage());
        }
    }
}
