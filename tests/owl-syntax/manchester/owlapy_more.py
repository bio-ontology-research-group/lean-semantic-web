"""owlapy ManchesterOWLSyntaxParser: 'not' before a restriction (O6), HasKey-free class expressions, single-letter names (O17)."""
from owlapy.parser import ManchesterOWLSyntaxParser
p = ManchesterOWLSyntaxParser(namespace="http://example.org/m#")
for s in ["not hates Self", "not (hates Self)", "not hates some Person", "Person and not hates some Person",
          "o", "e", "hasChild some o"]:
    try: print(repr(s), "->", p.parse_expression(s))
    except Exception as ex: print(repr(s), "-> ERROR", type(ex).__name__, str(ex)[:200])
