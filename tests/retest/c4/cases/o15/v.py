import json,jwt,jose.jwt,jose.jws
from jwcrypto import jwt as jct, jwk as jck
tok=open('cases/o15/token.jwt').read(); pem=open('cases/o15/pub.pem').read(); jw=open('cases/o15/pub.jwk').read()
try: r=jwt.decode(tok,pem,algorithms=['ES256'],audience='https://as.example',options={'verify_exp':False,'verify_iat':False}); print('PyJWT',jwt.__version__,': VERIFIED',jwt.get_unverified_header(tok))
except Exception as e: print('PyJWT: FAILED',type(e).__name__,e)
try: r=jose.jwt.decode(tok,json.loads(jw),algorithms=['ES256'],audience='https://as.example',options={'verify_exp':False,'verify_iat':False}); print('python-jose: VERIFIED',jose.jws.get_unverified_header(tok))
except Exception as e: print('python-jose: FAILED',type(e).__name__,e)
try:
    k=jck.JWK.from_json(jw); t=jct.JWT(jwt=tok,key=k,algs=['ES256'],check_claims={'exp':None,'iat':None}); print('jwcrypto: VERIFIED header',t.header)
except Exception as e: print('jwcrypto: FAILED',type(e).__name__,e)
