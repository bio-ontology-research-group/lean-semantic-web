import sys; sys.path.insert(0,'cases')
from pyldapi_harness import *
for uri in ["http://www.w3.org/ns/dx/conneg/altr","http://www.w3.org/ns/dx/connegp/altr"]:
    show(f"Accept-Profile: <{uri}>", req({"Accept-Profile":f"<{uri}>","Accept":"text/turtle"}))
x=make(req({"Accept-Profile":"<http://www.w3.org/ns/dx/conneg/altr>","Accept":"text/turtle"}))
print("Link header advertised by server:\n ", x.headers['Link'][:200])
print("Alternates RDF (excerpt):")
print("\n".join(x._generate_alt_profiles_rdf().serialize(format="turtle").splitlines()[:12]))
