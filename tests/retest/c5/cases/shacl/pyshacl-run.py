import sys, pyshacl
data, shapes = sys.argv[1:3]
try:
    conforms, g, text = pyshacl.validate(data, shacl_graph=shapes, data_graph_format='turtle', shacl_graph_format='turtle')
    print("conforms:", conforms); print(text)
except Exception as e:
    print("EXCEPTION:", type(e).__name__, str(e)[:400])
