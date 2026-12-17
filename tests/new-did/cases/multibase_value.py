import multibase, importlib.metadata as md
from multiformats import multibase as mf
import rdflib
from rdflib import Literal, URIRef
print("py-multibase",md.version("py-multibase"),"multiformats",md.version("multiformats"),"rdflib",rdflib.__version__)
MB=URIRef("https://w3id.org/security#multibase")
def as_int(b): return int.from_bytes(b,"big") if len(b) else 0
for s in ["z","z1","z11","uA","uAA","z2m","uZg"]:
    try: b=multibase.decode(s)
    except Exception as e: b=None; err=str(e)
    if b is None: print(repr(s),"py-multibase decode error:",err); continue
    print(f"{s!r:7} bytes={b.hex() or '(empty)':8} as big-endian integer={as_int(b)}")
# RDF side: typed literals with an unknown datatype are compared lexically
a,b=Literal("z1",datatype=MB),Literal("uA",datatype=MB)
print("rdflib Literal('z1',^^multibase) == Literal('uA',^^multibase):",a==b,"; ill-typed:",a.ill_typed,"; value:",a.value)
# RFC 4648 view: 'f' -> uZg (multiformats python, base64url)
print("multiformats-python base64url('f') =",mf.encode(b"f","base64url"),"; py-multibase =",multibase.encode("base64url",b"f").decode())
