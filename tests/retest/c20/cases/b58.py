import base58, multibase
from multiformats import multibase as mf
b=b"Hello World!"
print("python base58 b58encode:",base58.b58encode(b).decode())
print("py-multibase encode:",multibase.encode('base58btc',b))
print("python multiformats encode:",mf.encode(b,'base58btc'))
for s in ["2NEpo7TZRRrLZSi2U","2NEpo7TZRRrLZ0i2U"]:
    for name,f in [("python base58 b58decode",lambda x:base58.b58decode(x)),("py-multibase decode",lambda x:multibase.decode('z'+x)),("python multiformats decode",lambda x:mf.decode('z'+x))]:
        try: print("DECODE",s,name,"->",f(s).hex() if hasattr(f(s),'hex') else f(s))
        except Exception as e: print("DECODE",s,name,"-> raises",type(e).__name__+": "+str(e)[:100])
