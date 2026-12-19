import cbor2,binascii
from importlib.metadata import version
print("cbor2",version("cbor2"),"pycose",version("pycose"))
raw=binascii.unhexlify(open('cases/bsl_ex4_cose.hex').read().strip())
m=cbor2.loads(raw)
print("CBOR tag:",m.tag,"(18 = COSE_Sign1)")
prot,unprot,payload,sig=m.value
print("protected header (decoded):",cbor2.loads(prot))
print("unprotected header:",unprot)
print("payload bytes:",len(payload),"signature bytes:",len(sig))
from pycose.algorithms import CoseAlgorithm
from pycose.headers import Algorithm
for a in (-7,-9,-35):
    try: print("pycose CoseAlgorithm.from_id(%d) ->"%a, CoseAlgorithm.from_id(a).__name__)
    except Exception as e: print("pycose CoseAlgorithm.from_id(%d) -> %s: %s"%(a,type(e).__name__,e))
from pycose.messages import Sign1Message
try:
    msg=Sign1Message.decode(raw); print("pycose Sign1Message.decode OK; alg attribute:",msg.phdr.get(Algorithm), "; typ(16):",msg.phdr.get(16),"; content type(3):",msg.phdr.get(3))
except Exception as e: print("pycose Sign1Message.decode ->",type(e).__name__,e)
# control: a COSE_Sign1 made by pycose itself with ES256 (-7), decoded again by pycose
from pycose.keys import EC2Key
from pycose.keys.curves import P256
from pycose.headers import Algorithm as A
from pycose.algorithms import Es256
k=EC2Key.generate_key(crv=P256)
m=Sign1Message(phdr={A:Es256},uhdr={},payload=b'{}',key=k); enc=m.encode()
try:
    d=Sign1Message.decode(enc); print("control (pycose ES256 message) decodes: OK, alg:",d.phdr[A].__name__)
except Exception as e: print("control decode ->",type(e).__name__,e)
# the spec message with only the alg replaced by -7 (same bytes otherwise)
prot7=cbor2.dumps({1:-7})
raw7=cbor2.dumps(cbor2.CBORTag(18,[prot7,{},payload,sig]))
try:
    d=Sign1Message.decode(raw7); print("spec message with alg changed to -7 decodes: OK, alg:",d.phdr[A].__name__)
except Exception as e: print("spec message with alg changed to -7 ->",type(e).__name__,e)
