import json
from jwcrypto import jwk
doc=json.load(open("cases/CID-example13.json")); vm=doc["authentication"][1]; j=vm["publicKeyJwk"]
k=jwk.JWK(**{x:j[x] for x in ("kty","crv","x")})
tp=k.thumbprint()
print("jwcrypto RFC 7638 SHA-256 thumbprint:",tp); print("kid in example:",j["kid"])
print("kid equals thumbprint:",j["kid"]==tp); print("id contains kid:",j["kid"] in vm["id"])
