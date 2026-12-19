import json, sys, jsonschema, obographs as og
schema=json.load(open(sys.argv[1]))
E_=lambda: {"sub":"http://example.org/C","pred":"http://example.org/P","obj":"http://example.org/D"}
base=lambda: {"id":"http://example.org/g","nodes":[]}
inside=base(); inside["domainRangeAxioms"]=[{"predicateId":"http://example.org/P","allValuesFromEdges":[E_()]}]
atgraph=base(); atgraph["allValuesFromEdges"]=[E_()]
for name,g in (("inside domainRangeAxioms",inside),("directly on graph",atgraph)):
    d={"graphs":[g]}
    try: jsonschema.validate(d,schema); v="VALID"
    except Exception as e: v="INVALID "+str(e).splitlines()[0][:100]
    doc=og.GraphDocument.model_validate(d); gr=doc.graphs[0]
    print(f"[{name}] jsonschema: {v}; obographs-python graph.domainRangeAxioms:",
          [(a.predicateId,[(e.sub,e.pred,e.obj) for e in (a.allValuesFromEdges or [])]) for a in (gr.domainRangeAxioms or [])],
          "| extra on graph:", getattr(gr,'model_extra',None))
