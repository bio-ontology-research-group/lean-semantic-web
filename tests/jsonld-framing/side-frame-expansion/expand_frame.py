"""Expand a frame with PyLD's frame-expansion flag. Usage: python -I expand_frame.py"""
import json
from pyld import jsonld
f = {"@context": {"@vocab": "http://ex.org/"}, "@type": "T", "@explicit": True, "@embed": "@never", "p": {"@explicit": True}}
for o in [{'frameExpansion': True}, {'isFrame': True, 'keepFreeFloatingNodes': True}]:
    try:
        print(json.dumps(o), json.dumps(jsonld.expand(f, o)))
    except Exception as e:
        print(json.dumps(o), 'ERROR', e)
