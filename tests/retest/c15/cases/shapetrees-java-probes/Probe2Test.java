package com.janeirodigital.shapetrees.client.okhttp;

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

// Probe: plant DataRepositoryTree on /data/ which already contains projects/ > project-1/ > milestone-3/ ;
// print the manager resources the implementation writes for every resource of the hierarchy.
class Probe2Test {
    @Test
    void plantSecondTreeOverExistingHierarchy() throws Exception {
        RequestMatchingFixtureDispatcher dispatcher = new RequestMatchingFixtureDispatcher();
        mockOnGet(dispatcher, "/", "project/root-container");
        mockOnGet(dispatcher, "/.shapetree", "http/404");
        mockOnGet(dispatcher, "/static/shapetrees/project/shapetree", "shapetrees/project-shapetree-ttl");
        mockOnGet(dispatcher, "/static/shex/project/shex", "schemas/project-shex");
        mockOnGet(dispatcher, "/data/", "project/data-container");
        mockOnGet(dispatcher, "/data/.shapetree", "project/data-container-manager");
        mockOnGet(dispatcher, "/data/projects/", "project/projects-container");
        mockOnGet(dispatcher, "/data/projects/.shapetree", "project/projects-container-manager");
        mockOnPut(dispatcher, "/data/projects/.shapetree", "http/201");
        mockOnGet(dispatcher, "/data/projects/project-1/", "project/project-1-container");
        mockOnGet(dispatcher, "/data/projects/project-1/milestone-3/", "project/milestone-3-container-no-contains");
        for (String p : List.of("/data/projects/project-1/", "/data/projects/project-1/milestone-3/")) {
            mockOnGet(dispatcher, p + ".shapetree", List.of("http/404","http/404","http/404","http/404","http/404","http/404"));
            mockOnPut(dispatcher, p + ".shapetree", "http/201");
        }
        MockWebServer server = new MockWebServer();
        server.setDispatcher(dispatcher);
        OkHttpClient client = OkHttpValidatingClientFactory.get();
        ShapeTreeContext context = new ShapeTreeContext(null);
        URL target = toUrl(server, "/data/projects/");
        URL tree = toUrl(server, "/static/shapetrees/project/shapetree#ProjectCollectionTree");
        URL focus = null;
        Response r = plant(client, context, target, tree, focus);
        System.out.println("PROBE plant response: " + r.code());
        RecordedRequest rr;
        while ((rr = server.takeRequest(300, TimeUnit.MILLISECONDS)) != null) {
            System.out.println("PROBE request: " + rr.getMethod() + " " + rr.getPath());
            if (rr.getPath().endsWith(".shapetree") && !rr.getMethod().equals("GET")) {
                System.out.println("PROBE body of " + rr.getPath() + ":\n" + rr.getBody().readUtf8());
            }
        }
    }
}
