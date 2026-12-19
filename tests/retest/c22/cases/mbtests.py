import sys, multibase
from multibase import ENCODINGS
T = sys.argv[1]
def E(name, data):
    try:
        r = multibase.encode(name, data)
        print(f"{name}: {r!r}")
    except Exception as x: print(f"{name}: ERROR {type(x).__name__}: {x}")
def D(label, s):
    try:
        enc, dec = multibase.decode(s) if False else (multibase.get_codec(s).encoding, multibase.decode(s))
        print(f"{label}decode {s!r}: {enc} -> hex {dec.hex()} text {dec!r}")
    except Exception as x: print(f"{label}decode {s!r}: ERROR {type(x).__name__}: {x}")
def DA(s): D('', s)
b = lambda s: s.encode()
if T=='O1':
    for s in ['F4D756C74696261736520697320617765736F6D6521205C6F2F','BJV2WY5DJMJQXGZJANFZSAYLXMVZW63LFEEQFY3ZP','zYAjKoNbau5KiqmHPmSxYCvn66dA1vLmwbt','MTXVsdGliYXNlIGlzIGF3ZXNvbWUhIFxvLw==']: DA(s)
    print('known prefixes:', [e.code for e in ENCODINGS])
if T=='O2':
    E('identity', b('hi')); E('base256emoji', b('hi')); E('base16', b('hi'))
    DA('\x00hi')
    DA(multibase.encode('base256emoji', b('hi')).decode())
    DA(multibase.encode('base256emoji', b('hi')))
    print('identity code:', [e.code for e in ENCODINGS if e.encoding=='identity'], 'emoji code:', [e.code for e in ENCODINGS if e.encoding=='base256emoji'])
if T=='O5':
    bb = bytes([0xfb,0xff,0xfe,0x3e,0xfb])
    E('base64', bb); E('base64url', bb); E('base32', b('hello')); E('base32upper', b('hello'))
    for s in ['bnbswy3dp','bNBSWY3DP','BNBSWY3DP','Bnbswy3dp','m+//+Pvs','u-__-Pvs','m-__-Pvs','u+//+Pvs']: DA(s)
if T=='O6':
    E('identity', b('hi')); E('identity', bytes([0,1,255])); DA('\x00hi')
    print('identity in registry:', any(e.encoding=='identity' for e in ENCODINGS))
if T=='O7':
    E('base58btc', b('Hello World!')); E('base58btc', bytes([0,0,1,2,3])); E('base58btc', b'') ; E('base58btc', bytes([0,0,0]))
    for s in ['z2NEpo7TZRRrLZSi2U','zYAjKoNbau5KiqmHPmSxYCvn66dA1vLmwbt','z112bP']: DA(s)
if T=='O8':
    r = multibase.encode('base64pad', b('x'*100)); print('base64pad of 100 bytes: length', len(r), 'contains newline:', b'\n' in r or b'\r' in r); print(r)
    plain = multibase.encode('base64pad', b('hello hello hello hello')).decode()
    wrapped = plain[0]+'\r\n'.join(plain[1:][i:i+8] for i in range(0,len(plain)-1,8))
    DA(plain); DA(wrapped)
if T=='O9':
    cases={'00 00 ff 01':[0,0,255,1],'00':[0],'ff':[255],'empty':[],'Hi (48 69)':[0x48,0x69],'01':[1],'00 01':[0,1]}
    for k,v in cases.items():
        for n in ['base2','base8','base10']:
            print(f'[{k}] ', end=''); E(n, bytes(v))
    for n in ['base2','base8','base10']:
        e = multibase.encode(n, bytes([0,0,255,1])); 
        try: print('round trip 00 00 ff 01 via', n, ':', e, '->', multibase.decode(e).hex())
        except Exception as x: print('round trip', n, 'ERROR', x)
    print('cross-decoding the two encodings seen for 00 00 ff 01 (A = bit-group style, B = whole-number style):')
    for x in ['000000000000000001111111100000001','0001111111100000001','700000377002','700177401']: DA(x)
    DA('0000000001'); DA('90'); DA('9'); DA('7')
if T=='O10':
    E('base36', b('Hello')); E('base36upper', b('Hello'))
    for s in ['KFSBYC3Z5','Kfsbyc3z5','kfsbyc3z5','kFSBYC3Z5']: DA(s)
