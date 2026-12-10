import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.OWLXMLDocumentFormat;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;

public class RunW3CExtOwlApi {
    public static void main(String[] args) throws Exception {
        String mode = args[0];
        Path dir = Paths.get(args[1]);
        Path manifest = Paths.get(args[2]);
        List<String> lines = Files.readAllLines(manifest);

        if (mode.equals("export")) {
            Path owxDir = Paths.get(args[3]);
            Files.createDirectories(owxDir);
            for (int i = 1; i < lines.size(); i++) {
                String[] parts = lines.get(i).split("\t");
                String id = parts[0];
                Path ofn = dir.resolve(id + ".ofn");
                Path owx = owxDir.resolve(id + ".owx");
                try {
                    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
                    OWLOntology o = m.loadOntologyFromOntologyDocument(ofn.toFile());
                    m.saveOntology(o, new OWLXMLDocumentFormat(), IRI.create(owx.toFile()));
                } catch (Throwable t) {
                    System.err.println("EXPORT FAIL " + id + ": " + t);
                }
            }
            return;
        }

        String factoryClass = args[3];
        Path outFile = Paths.get(args[4]);
        long timeoutSec = Long.parseLong(args[5]);
        OWLReasonerFactory factory = (OWLReasonerFactory) Class.forName(factoryClass).getDeclaredConstructor().newInstance();

        try (PrintWriter out = new PrintWriter(Files.newBufferedWriter(outFile))) {
            out.println("test\tkind\toutcome\tverdict\tseconds\tdetail");
            for (int i = 1; i < lines.size(); i++) {
                String[] parts = lines.get(i).split("\t");
                String id = parts[0];
                String kind = parts[1];
                Path ofn = dir.resolve(id + ".ofn");
                long t0 = System.nanoTime();
                ExecutorService ex = Executors.newSingleThreadExecutor();
                Future<String[]> fut = ex.submit(() -> {
                    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
                    OWLOntology o = m.loadOntologyFromOntologyDocument(ofn.toFile());
                    OWLReasoner r = factory.createNonBufferingReasoner(o);
                    try {
                        boolean cons = r.isConsistent();
                        return new String[]{"ok", cons ? "consistent" : "inconsistent", ""};
                    } finally {
                        try { r.dispose(); } catch (Throwable ignored) {}
                    }
                });
                String outcome = "refused", verdict = "-", detail = "";
                try {
                    String[] res = fut.get(timeoutSec, TimeUnit.SECONDS);
                    verdict = res[1];
                    if (kind.equals("SyntaxRejectionTest")) {
                        outcome = "fail"; // accepted a non-regular ontology!
                        detail = "accepted-nonregular:" + verdict;
                    } else if (kind.equals("ConsistencyTest")) {
                        outcome = verdict.equals("consistent") ? "pass" : "fail";
                    } else if (kind.equals("InconsistencyTest")) {
                        outcome = verdict.equals("inconsistent") ? "pass" : "fail";
                    }
                } catch (TimeoutException te) {
                    fut.cancel(true);
                    outcome = "timeout";
                    detail = "timeout-" + timeoutSec + "s";
                } catch (ExecutionException ee) {
                    Throwable cause = ee.getCause();
                    String msg = cause != null ? cause.getClass().getSimpleName() + ": " + cause.getMessage() : ee.toString();
                    detail = msg.replace('\t', ' ').replace('\n', ' ');
                    if (detail.length() > 220) detail = detail.substring(0, 220);
                    if (kind.equals("SyntaxRejectionTest")) {
                        outcome = "pass"; // properly rejected non-regular ontology!
                        verdict = "rejected";
                    } else {
                        outcome = "refused";
                    }
                } finally {
                    ex.shutdownNow();
                }
                double sec = (System.nanoTime() - t0) / 1e9;
                out.printf(Locale.ROOT, "%s\t%s\t%s\t%s\t%.2f\t%s%n", id, kind, outcome, verdict, sec, detail);
                out.flush();
            }
        }
    }
}
