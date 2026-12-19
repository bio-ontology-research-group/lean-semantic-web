from jwcrypto import jws, jwk
tok=open('cases/o15/token.jwt').read(); k=jwk.JWK.from_json(open('cases/o15/pub.jwk').read())
s=jws.JWS(); s.deserialize(tok); s.verify(k,alg='ES256'); print('jwcrypto signature: VERIFIED, header',s.jose_header)
