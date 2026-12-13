import uri_template, uritemplate, importlib.metadata as md
print("uri-template", md.version("uri-template"), "uritemplate", md.version("uritemplate"))
T = ["http://example.com/it's/{x}", "http://example.com/{x}'s", "http://example.com/a(b)*+,;={x}", "http://example.com/it\"s/{x}"]
for t in T:
    print("TEMPLATE", t)
    try:
        ut = uri_template.URITemplate(t)
        print("  uri_template.URITemplate expand:", ut.expand(x="a b"))
    except Exception as e: print("  uri_template.URITemplate ERROR", type(e).__name__, e)
    try:
        print("  uritemplate.expand:", uritemplate.expand(t, x="a b"))
    except Exception as e: print("  uritemplate ERROR", type(e).__name__, e)
