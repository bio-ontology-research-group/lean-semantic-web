# NVCX-16, second implementation: python base45 0.4.5 (RFC 9285) on Example 20 of the Barcodes spec
import base45, cbor2, sys
text = open(sys.argv[1], encoding='utf8').read()
assert text.startswith('VC1-R')
raw = base45.b45decode(text[5:])
print('python base45 0.4.5 decode: bytes =', len(raw), '| first bytes', raw[:6].hex())
print('re-encode equals spec text:', base45.b45encode(raw).decode() == text[5:])
obj = cbor2.loads(raw)
print('CBOR parses; tag', hex(obj.tag) if hasattr(obj, 'tag') else type(obj))
