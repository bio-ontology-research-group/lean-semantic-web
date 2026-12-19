import base64, re, sys
def payload(n):
    t = open(f'cases/example{n}.bin','rb').read().decode('latin1')
    i = t.index('ZZZZA')+5
    return t[i:t.index('\r', i)]
for n in (13, 21):
    p = payload(n)
    try:
        r = base64.urlsafe_b64decode(p); print(f'python base64.urlsafe_b64decode Ex{n}: ok {len(r)} bytes')
    except Exception as e: print(f'python base64.urlsafe_b64decode Ex{n}: ERROR {e}')
    # strict: alphabet check first (urlsafe_b64decode silently accepts + and /)
    if re.fullmatch(r'[A-Za-z0-9_\-]*={0,2}', p): print(f'python strict base64url alphabet check Ex{n}: pass')
    else: print(f'python strict base64url alphabet check Ex{n}: FAIL, characters outside A-Z a-z 0-9 - _ : {sorted(set(re.findall(r"[^A-Za-z0-9_=\-]", p)))}')
a=base64.urlsafe_b64decode(payload(13)); b=base64.urlsafe_b64decode(payload(21)); print('same bytes decoded from Ex13 and Ex21 text (python lenient):', a==b)
