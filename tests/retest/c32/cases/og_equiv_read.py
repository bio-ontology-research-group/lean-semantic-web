import json, sys, obographs as og, fastobo, pronto
for name in ("equivalentNodesSets","equivalenceSet"):
    d={"graphs":[{"id":"http://example.org/g","nodes":[{"id":"http://example.org/A","type":"CLASS"},{"id":"http://example.org/B","type":"CLASS"}],
      name:[{"representativeNodeId":"http://example.org/A","nodeIds":["http://example.org/A","http://example.org/B"]}]}]}
    gr=og.GraphDocument.model_validate(d).graphs[0]
    print(f"[member named {name}] obographs-python equivalentNodesSets:", [(e.representativeNodeId,e.nodeIds) for e in (gr.equivalentNodesSets or [])])
    f=f"cases/og_equiv_{name}.json"; json.dump(d,open(f,"w"))
    g=fastobo.load_graph(f)
    print(f"[member named {name}] fastobo frames:", [str(fr).replace("\n"," / ") for fr in g])
