package com.janeirodigital.shapetrees.client.okhttp;

import com.janeirodigital.shapetrees.core.enums.ShapeTreeResourceType;
import com.janeirodigital.shapetrees.core.validation.*;
import com.janeirodigital.shapetrees.tests.fixtures.RequestMatchingFixtureDispatcher;
import okhttp3.mockwebserver.MockWebServer;
import org.junit.jupiter.api.Test;

import java.net.URL;
import java.util.Collections;
import java.util.List;

import static com.janeirodigital.shapetrees.tests.fixtures.DispatcherHelper.mockOnGet;
import static com.janeirodigital.shapetrees.tests.fixtures.MockWebServerHelper.toUrl;

class C11TreeTests {
    @Test
    void run() throws Exception {
        OkHttpValidatingClientFactory.get();
        RequestMatchingFixtureDispatcher dispatcher = new RequestMatchingFixtureDispatcher();
        mockOnGet(dispatcher, "/trees", "c11/trees-ttl");
        MockWebServer server = new MockWebServer();
        server.setDispatcher(dispatcher);
        URL container = toUrl(server, "/trees#ContainerTree");
        URL child = toUrl(server, "/trees#ChildTree");
        URL other = toUrl(server, "/trees#OtherTree");
        URL emptyParent = toUrl(server, "/trees#EmptyParent");
        URL typo = toUrl(server, "/trees#TypoTree");
        String host = "http://localhost:" + server.getPort();

        // NDX-19: the property the vocabulary defines (st:expectsType) versus the property named in the algorithm (st:expectedType)
        try { ShapeTreeFactory.getShapeTree(typo); System.out.println("C11 NDX-19 tree with st:expectedType only: loaded"); }
        catch (Exception e) { System.out.println("C11 NDX-19 tree with st:expectedType only: " + e.getClass().getSimpleName() + ": " + e.getMessage()); }
        ShapeTree childTree = ShapeTreeFactory.getShapeTree(child);
        ValidationResult r1 = childTree.validateResource("x", ShapeTreeResourceType.CONTAINER, null, Collections.emptyList());
        System.out.println("C11 NDX-19 tree with st:expectsType st:Resource, resource offered is a Container: valid=" + r1.isValid() + " message=" + r1.getMessage().replace(host, "<host>"));
        ValidationResult r1b = childTree.validateResource("x", ShapeTreeResourceType.RESOURCE, null, Collections.emptyList());
        System.out.println("C11 NDX-19 same tree, resource offered is a Resource: valid=" + r1b.isValid());

        // NDX-20: target tree has no st:contains but is not listed in the parent's st:contains
        ShapeTree parent = ShapeTreeFactory.getShapeTree(container);
        ValidationResult r2 = parent.validateContainedResource("x", ShapeTreeResourceType.RESOURCE, List.of(other), null, Collections.emptyList());
        System.out.println("C11 NDX-20 parent contains=[ChildTree]; target tree OtherTree (no st:contains, not listed in parent): valid=" + r2.isValid() + " message=" + r2.getMessage().replace(host, "<host>"));
        ShapeTree emptyP = ShapeTreeFactory.getShapeTree(emptyParent);
        ValidationResult r3 = emptyP.validateContainedResource("x", ShapeTreeResourceType.RESOURCE, List.of(child), null, Collections.emptyList());
        System.out.println("C11 NDX-20 parent without st:contains, target ChildTree: valid=" + r3.isValid());
        ValidationResult r4 = parent.validateContainedResource("x", ShapeTreeResourceType.RESOURCE, List.of(child), null, Collections.emptyList());
        System.out.println("C11 NDX-20 parent contains=[ChildTree]; target ChildTree: valid=" + r4.isValid());
    }
}
