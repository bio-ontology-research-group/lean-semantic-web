import sys
from pyld import jsonld
PA,PB,PC=sys.argv[1:4]
for label,path,port in [("200 valid","ok",PA),("404","missing",PA),("200 broken JSON","bad",PA),("200 HTML","html",PA),("unreachable port","ok",PC)]:
    url=f"http://127.0.0.1:{port}/{path}/did.json"
    try:
        x=jsonld.requests_document_loader()(url); print("pyld load_document",label.ljust(16),"-> returned document of type",type(x['document']).__name__)
    except Exception as e: print("pyld load_document",label.ljust(16),"-> raises",type(e).__name__+":",str(e)[:90].replace("\n"," "))
