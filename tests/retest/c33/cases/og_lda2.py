import json,sys,obographs as og
for f in sys.argv[1:]:
    g=og.GraphDocument.model_validate(json.load(open(f))).graphs[0]
    print(f,"obographs-py graph-level logicalDefinitionAxioms read:",len(g.logicalDefinitionAxioms or []),"| graph meta:",g.meta)
