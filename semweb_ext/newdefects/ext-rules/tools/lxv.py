import sys, lxml.etree as E
schema = sys.argv[1]
try:
    s = E.XMLSchema(E.parse(schema))
    print("SCHEMA", schema, "loaded")
except E.XMLSchemaParseError as e:
    print("SCHEMA", schema, "FAILED TO LOAD:", e); sys.exit(0)
for f in sys.argv[2:]:
    try:
        d = E.parse(f, E.XMLParser(load_dtd=True, resolve_entities=True, no_network=True))
    except Exception as e:
        print("NOTWF  ", f, e); continue
    ok = s.validate(d)
    print("VALID  " if ok else "INVALID", f)
    for er in s.error_log: print("   line", er.line, er.message)
