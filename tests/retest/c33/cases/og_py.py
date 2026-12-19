import json,sys,obographs as og
for f in sys.argv[1:]:
    d=json.load(open(f))
    try:
        doc=og.GraphDocument.model_validate(d); g=doc.graphs[0]
        print(f,"obographs-py ACCEPTED; graph meta:",g.meta, "| node meta:",[n.meta for n in (g.nodes or [])][:1])
    except Exception as e: print(f,"obographs-py REJECTED:",type(e).__name__,str(e).replace("\n"," | ")[:260])
