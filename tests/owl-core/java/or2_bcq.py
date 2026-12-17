# owlready2 native SPARQL engine (after HermiT reasoning) on the two conjunctive-query cases
import sys, owlready2
from owlready2 import World, sync_reasoner
print("owlready2", owlready2.VERSION)
cases = [("t3a-anon-assert.owl", "SELECT ?c WHERE { _:b a ?c . FILTER(?c = <http://example.org/nd#C>) }"),
         ("t3a-anon-assert.owl", "SELECT ?x WHERE { ?x a <http://example.org/nd#C> }"),
         ("t3b-exist.owl", "SELECT ?c WHERE { <http://example.org/nd#a> <http://example.org/nd#p> _:b . _:b a ?c . FILTER(?c = <http://example.org/nd#D>) }"),
         ("t3b-exist.owl", "SELECT ?y WHERE { <http://example.org/nd#a> <http://example.org/nd#p> ?y . ?y a <http://example.org/nd#D> }")]
for f, q in cases:
    w = World(); onto = w.get_ontology("file://" + sys.argv[1] + "/" + f).load()
    with onto: sync_reasoner(w, infer_property_values=True, debug=0)
    try: print(f, "|", q, "->", list(w.sparql(q)))
    except Exception as e: print(f, "|", q, "-> EXC", type(e).__name__, str(e)[:150])
