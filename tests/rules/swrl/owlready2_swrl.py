import sys
from owlready2 import *
import owlready2
def run(label, rule_body, rule_head="res(?x, 'yes')"):
    onto = get_ontology("http://example.org/t_%s#" % label.replace('(', '_').replace(')', '').replace(',', '_').replace('.', '_'))
    with onto:
        class I(Thing): pass
        class a(I >> int, DataProperty): pass
        class b(I >> float, DataProperty): pass
        class res(I >> str, DataProperty): pass
        i = I("i"); i.a = [1]; i.b = [1.0]
        r = Imp()
        r.set_as_rule("I(?x), a(?x,?p), b(?x,?q), %s -> %s" % (rule_body, rule_head))
    try:
        sync_reasoner_pellet([onto], infer_property_values=True, infer_data_property_values=True, debug=0)
        print(label, '-> res =', i.res)
    except Exception as e:
        msg = str(e).strip().splitlines()
        print(label, '-> ERROR', type(e).__name__, (msg[-1][:200] if msg else ''))
run('equal(1,1.0)', 'equal(?p,?q)')
run('notEqual(1,1.0)', 'notEqual(?p,?q)')
run('lessThanOrEqual(1,1.0)', 'lessThanOrEqual(?p,?q)')
