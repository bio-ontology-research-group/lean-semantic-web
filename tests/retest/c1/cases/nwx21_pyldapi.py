import sys; sys.path.insert(0,'cases')
from pyldapi_harness import *
show("QSA fixed keywords: ?_profile=dcat&_mediatype=application/ld+json", req(qs="_profile=dcat&_mediatype=application/ld%2Bjson"))
show("QSA alternate keyword: ?_view=dcat", req(qs="_view=dcat"))
show("QSA list profiles: ?_profile=alt", req(qs="_profile=alt"))
x=make(req())   # plain request without any QSA
print("Response headers of a plain request (this is where a client could discover the key):")
for l in x.headers['Link'].split(', <'):
    print("  Link: <"+l.lstrip('<')[:170])
