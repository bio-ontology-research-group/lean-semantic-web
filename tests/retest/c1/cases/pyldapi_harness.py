import sys
from starlette.requests import Request
from pyldapi.renderer import Renderer
from pyldapi.profile import Profile

def req(headers=None, qs=""):
    h=[(k.lower().encode(),v.encode()) for k,v in (headers or {}).items()]
    return Request({"type":"http","method":"GET","path":"/thing/1","query_string":qs.encode(),"headers":h,"scheme":"http","server":("x",80)})

class R(Renderer):
    pass

def make(r):
    profs={
     'dcat': Profile('http://example.org/profile/dcat','DCAT','dcat view',['text/turtle','application/ld+json'],'text/turtle'),
     'html': Profile('http://example.org/profile/page','Page','html page',['text/html'],'text/html'),
    }
    return R(r,'http://example.org/thing/1',profs,'html')

def show(title,r):
    x=make(r)
    print(f"{title}\n  -> profile={x.profile} mediatype={x.mediatype} error={x.vf_error}")
    return x
