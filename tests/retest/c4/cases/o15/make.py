import json,base64
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
b=lambda x: base64.urlsafe_b64encode(x).rstrip(b'=').decode()
k=ec.generate_private_key(ec.SECP256R1())
hdr={"typ":"JWT","kid":"12dbe73a","kty":"EC","alg":"ES256","crv":"P-256"}   # LWS OIDC Example 1 header, verbatim
pay={"sub":"https://id.example/end-user","iss":"https://openid.example","azp":"https://client.example/17da1b","aud":["https://client.example/17da1b","https://as.example"],"iat":1761313600,"exp":1761313900}
si=b(json.dumps(hdr,separators=(',',':')).encode())+'.'+b(json.dumps(pay,separators=(',',':')).encode())
r,s=decode_dss_signature(k.sign(si.encode(),ec.ECDSA(hashes.SHA256())))
tok=si+'.'+b(r.to_bytes(32,'big')+s.to_bytes(32,'big'))
open('cases/o15/token.jwt','w').write(tok)
open('cases/o15/pub.pem','wb').write(k.public_key().public_bytes(serialization.Encoding.PEM,serialization.PublicFormat.SubjectPublicKeyInfo))
n=k.public_key().public_numbers()
jwk={"kty":"EC","crv":"P-256","alg":"ES256","kid":"12dbe73a","x":b(n.x.to_bytes(32,'big')),"y":b(n.y.to_bytes(32,'big'))}
json.dump(jwk,open('cases/o15/pub.jwk','w'))
print(tok)
