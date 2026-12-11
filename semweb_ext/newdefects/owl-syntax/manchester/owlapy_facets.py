"""Parse Manchester class expressions with owlapy's ManchesterOWLSyntaxParser and print the facets."""
import sys
from owlapy.parser import ManchesterOWLSyntaxParser
from owlapy.render import ManchesterOWLSyntaxOWLObjectRenderer
p = ManchesterOWLSyntaxParser(namespace="http://example.org/m#")
for s in ["hasAge some integer[< 0]", "hasAge some integer[<= 0 , >= 150]", "hasAge some integer[< 12 , >= 19]"]:
    try:
        ce = p.parse_expression(s)
        print(repr(s), "->", ce)
    except Exception as e:
        print(repr(s), "-> ERROR", type(e).__name__, str(e)[:300])
