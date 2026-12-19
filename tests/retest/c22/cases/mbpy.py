import multibase, multiformats
print(multibase.__file__)
print([e for e in dir(multibase)])
from multibase import ENCODINGS
for e in ENCODINGS: print(e.encoding, repr(e.code))
