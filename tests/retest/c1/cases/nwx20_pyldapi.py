import sys; sys.path.insert(0,'cases')
from pyldapi_harness import *
# Resource: profile "page" offers only text/html; profile "dcat" offers only turtle / json-ld.
show("1) Accept: text/html only (no profile asked)", req({"Accept":"text/html"}))
show("2) Accept-Profile: dcat only", req({"Accept-Profile":"<http://example.org/profile/dcat>"}))
show("3) Accept: text/html AND Accept-Profile: dcat  (media type preference text/html q=1, profile dcat)",
     req({"Accept":"text/html","Accept-Profile":"<http://example.org/profile/dcat>"}))
show("4) Accept: text/turtle;q=0.1, text/html;q=1.0 AND Accept-Profile: dcat",
     req({"Accept":"text/turtle;q=0.1, text/html;q=1.0","Accept-Profile":"<http://example.org/profile/dcat>"}))
show("5) Accept: text/html AND Accept-Profile: unknown profile",
     req({"Accept":"text/html","Accept-Profile":"<http://example.org/profile/nonexistent>"}))
