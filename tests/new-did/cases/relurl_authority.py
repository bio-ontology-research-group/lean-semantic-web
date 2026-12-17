from pyld import jsonld
refs=["#key-1","?service=files","/path","key-1"]
for base in ["did:example:123456789abcdefghi","did://example:123456789abcdefghi"]:
    doc={"@context":{"auth":{"@id":"https://example.org/v#auth","@type":"@id","@container":"@set"}},"@id":base,"auth":refs}
    ex=jsonld.expand(doc,{"base":base})
    print("pyld base",base,"->",[x["@id"] for x in ex[0]["https://example.org/v#auth"]])
