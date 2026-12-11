"""usage: validate.py schema.xsd doc...  -- libxml2 (lxml) and xmlschema (XSD 1.0 and 1.1)"""
import sys, os, lxml, lxml.etree as ET, xmlschema
sch = sys.argv[1]
print("lxml", lxml.__version__, "libxml2", ".".join(map(str, ET.LIBXML_VERSION)), "| xmlschema", xmlschema.__version__)
lx = ET.XMLSchema(ET.parse(sch, ET.XMLParser(resolve_entities=True, load_dtd=True)))
try: xs10 = xmlschema.XMLSchema10(sch)
except Exception as e: xs10 = None; print("xmlschema 1.0 load error:", str(e)[:300])
try: xs11 = xmlschema.XMLSchema11(sch)
except Exception as e: xs11 = None; print("xmlschema 1.1 load error:", str(e)[:300])
for d in sys.argv[2:]:
    n = os.path.basename(d)
    ok = lx.validate(ET.parse(d))
    print(f"{n}: libxml2 {'VALID' if ok else 'INVALID ' + str(lx.error_log.last_error)[:200]}")
    for name, xs in (("xmlschema-1.0", xs10), ("xmlschema-1.1", xs11)):
        if xs is None: continue
        try: xs.validate(d); print(f"{n}: {name} VALID")
        except Exception as e: print(f"{n}: {name} INVALID " + " ".join(str(e).split())[:200])
