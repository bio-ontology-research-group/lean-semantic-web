# NVCX-5: decode the proofValue of Example 90 of the ECDSA Cryptosuites 1.0 specification (saved in ecdsa_example90_proofvalue.txt)
import base64, sys, cbor2
raw = open(sys.argv[1]).read().strip()
b = base64.urlsafe_b64decode(raw[1:] + '=' * (-len(raw[1:]) % 4))
print('header bytes', b[:3].hex(), '| total', len(b), 'bytes')
c = cbor2.loads(b[3:])
print('components:', [(type(x).__name__, len(x)) for x in c])
print('publicKey length', len(c[1]), '| starts with', c[1][:2].hex(), '| spec 3.5.8 step 4 demands length 36')
