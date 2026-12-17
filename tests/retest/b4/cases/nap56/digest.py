import hashlib, sys
B2 = {"credentials-vocabulary (https://www.w3.org/2018/credentials/index.jsonld)": ("cred-index.jsonld", "9db03c54d69a8ec3944f10770e342b33e58a79045c957c35d51285976fc467c4"),
      "security-vocabulary (https://w3id.org/security)": ("sec-vocab.jsonld", "689af6f3"),
      "credentials v2 context (B.1, control)": ("vc2.jsonld", "59955ced")}
L = sys.argv[1]
for name, (f, want) in B2.items():
    got = hashlib.sha256(open(L + "/" + f, "rb").read()).hexdigest()
    print(name); print("  Recommendation prints : %s%s" % (want, "" if len(want) == 64 else "..."))
    print("  saved copy hashes to  : %s" % got); print("  match:", got.startswith(want))
