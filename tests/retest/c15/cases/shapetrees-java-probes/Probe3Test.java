package com.janeirodigital.shapetrees.client.okhttp;

import com.janeirodigital.shapetrees.core.enums.ContentType;
import com.janeirodigital.shapetrees.core.validation.ShapeTreeContext;
import com.janeirodigital.shapetrees.tests.fixtures.RequestMatchingFixtureDispatcher;
import okhttp3.OkHttpClient;
import okhttp3.Response;
import okhttp3.mockwebserver.MockWebServer;
import okhttp3.mockwebserver.RecordedRequest;
import org.junit.jupiter.api.*;
import java.net.URL;
import java.util.List;
import java.util.concurrent.TimeUnit;
import static com.janeirodigital.shapetrees.client.okhttp.OkHttpShapeTreeClient.*;
import static com.janeirodigital.shapetrees.tests.fixtures.DispatcherHelper.*;
import static com.janeirodigital.shapetrees.tests.fixtures.MockWebServerHelper.toUrl;

// Probe: POST a new child container, with no target shape tree given, into
//  (A) /data/projects/  managed by DataCollectionTree  (st:contains is empty)
//  (B) /data/           managed by DataRepositoryTree  (st:contains DataCollectionTree)
class Probe3Test {
    RequestMatchingFixtureDispatcher base() {
        RequestMatchingFixtureDispatcher d = new RequestMatchingFixtureDispatcher();
        mockOnGet(d, "/", "project/root-container");
        mockOnGet(d, "/.shapetree", "http/404");
        mockOnGet(d, "/static/shapetrees/project/shapetree", "shapetrees/project-shapetree-ttl");
        mockOnGet(d, "/static/shex/project/shex", "schemas/project-shex");
        mockOnGet(d, "/data/", "project/data-container");
        mockOnGet(d, "/data/.shapetree", "project/data-container-manager");
        mockOnGet(d, "/data/projects/", "project/projects-container-no-contains");
        mockOnGet(d, "/data/projects/.shapetree", "project/projects-container-manager");
        return d;
    }
    void run(String label, String parent, String child) throws Exception {
        RequestMatchingFixtureDispatcher d = base();
        mockOnGet(d, parent + child + "/", List.of("http/404", "http/404", "http/404"));
        mockOnPut(d, parent + child + "/", "http/201");
        mockOnPut(d, parent + child + "/.shapetree", "http/201");
        mockOnGet(d, parent + child + "/.shapetree", List.of("http/404", "http/404", "http/404"));
        MockWebServer server = new MockWebServer();
        server.setDispatcher(d);
        String body = "PREFIX ex: <http://www.example.com/ns/ex#> \n<#thing> ex:name \"unrelated\" . \n";
        Response r = post(OkHttpValidatingClientFactory.get(), new ShapeTreeContext(null), toUrl(server, parent), null, null, child, true, body, ContentType.TEXT_TURTLE);
        System.out.println("PROBE " + label + ": POST " + parent + " slug=" + child + " (no target shape tree) -> HTTP " + r.code());
        RecordedRequest rr;
        while ((rr = server.takeRequest(200, TimeUnit.MILLISECONDS)) != null) System.out.println("PROBE   request: " + rr.getMethod() + " " + rr.getPath());
    }
    @Test void probe() throws Exception {
        run("A (tree has empty st:contains)", "/data/projects/", "stray");
        run("B (tree contains DataCollectionTree)", "/data/", "stray");
    }
}
