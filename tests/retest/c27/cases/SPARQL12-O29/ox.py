import pyoxigraph as ox, sys
st=ox.Store()
st.load(open(sys.argv[1],'rb').read(), format=ox.RdfFormat.TURTLE, base_iri="http://example.org/base/")
r=st.query(open(sys.argv[2]).read())
import io
b=io.BytesIO(); r.serialize(b, format=ox.QueryResultsFormat.JSON); print(b.getvalue().decode())
print("pyoxigraph", ox.__version__ if hasattr(ox,'__version__') else '')
