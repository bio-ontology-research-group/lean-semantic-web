import sys, importlib.metadata as md
import requests, httpx, link_header as LinkHeader
from requests.utils import parse_header_links
print("requests", md.version("requests"), "| httpx", md.version("httpx"), "| LinkHeader", md.version("linkheader"))
for line in open(sys.argv[1]):
    k, v = line.rstrip("\n").split("\t", 1)
    print("CASE", k, v)
    print("  requests parse_header_links:", parse_header_links(v))
    r = requests.Response(); r.headers["Link"] = v
    print("  requests Response.links:", r.links)
    hr = httpx.Response(200, headers={"Link": v})
    print("  httpx Response.links:", hr.links)
    try:
        ls = LinkHeader.parse(v)
        print("  LinkHeader.parse:", [(l.href, l.attr_pairs) for l in ls.links])
        print("  LinkHeader.links_by_attr_pairs([('rel','next')]):", [l.href for l in ls.links_by_attr_pairs([('rel','next')])])
    except Exception as e: print("  LinkHeader ERROR", type(e).__name__, e)
