# ASK the published files for the IRIs that OWL-Time's text names (run with python -I)
import sys, rdflib
from rdflib import URIRef, RDF
time_f, greg_f = sys.argv[1], sys.argv[2]
t = rdflib.Graph().parse(time_f, format="turtle"); g = rdflib.Graph().parse(greg_f, format="turtle")
T = "http://www.w3.org/2006/time#"
print("rdflib", rdflib.__version__)
for u in ["unitSecond","unitMinute","unitHour","unitDay","unitWeek","unitMonth","unitYear","unitDecade","unitCentury","unitMillenium","unitMillennium"]:
    print("time:%-14s typed in served time.ttl: %s" % (u, (URIRef(T+u), RDF.type, None) in t))
G = {"doc 'greg:' (section 2) ": "http://www.w3.org/ns/time/gregorian#January", "file prefix": "http://www.w3.org/ns/time/gregorian/January"}
for k,v in G.items():
    print("%s %s typed in gregorian.ttl: %s" % (k, v, (URIRef(v), RDF.type, None) in g))
