# Minimal local mock of a Shape Trees server for one reference client. Scenarios by path prefix:
#  /A/  resource advertises its (not yet existing) manager through a managedBy Link header
#  /B/  resource does NOT advertise any manager (no managedBy Link), manager resource does not exist
#  /C/  resource managed, manager body = whatever was PUT earlier (valid manager written by the client itself)
#  /D/  manager exists but body is not parseable Turtle
#  /E/  manager exists, parseable Turtle, but nothing in it is a shape tree manager
import sys, http.server
store={}
ST='http://www.w3.org/ns/shapetrees#'
PORT=int(sys.argv[1])
TREE=f"""@prefix st: <{ST}> .
<http://127.0.0.1:{PORT}/st/tree> a st:ShapeTree ; st:expectsType st:Resource .
"""
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self,*a): sys.stderr.write("MOCK %s %s\n"%(self.command,self.path))
    def send(self,code,body=b'',headers=()):
        self.send_response(code)
        for k,v in headers: self.send_header(k,v)
        self.send_header('Content-Length',str(len(body))); self.end_headers()
        if self.command!='HEAD': self.wfile.write(body)
    def do_HEAD(self): self.do_GET()
    def do_GET(self):
        p=self.path; base=f'http://127.0.0.1:{PORT}'
        if p=='/st/tree': return self.send(200,TREE.encode(),[('Content-Type','text/turtle')])
        if p.endswith('.shapetree'):
            res=p[:-len('.shapetree')]
            if p in store: return self.send(200,store[p],[('Content-Type','text/turtle'),('Link',f'<{base}{res}>; rel="{ST}manages"')])
            if p.startswith('/D/'): return self.send(200,b'this is { not turtle',[('Content-Type','text/turtle'),('Link',f'<{base}{res}>; rel="{ST}manages"')])
            if p.startswith('/E/'): return self.send(200,b'<> a <http://example.org/Other> .\n',[('Content-Type','text/turtle'),('Link',f'<{base}{res}>; rel="{ST}manages"')])
            return self.send(404)
        if p.startswith('/B/'): return self.send(200,b'<> a <http://example.org/Thing> .\n',[('Content-Type','text/turtle')])
        if p[:3] in ('/A/','/C/','/D/','/E/'):
            return self.send(200,b'<> a <http://example.org/Thing> .\n',[('Content-Type','text/turtle'),('Link',f'<{base}{p}.shapetree>; rel="{ST}managedBy"')])
        return self.send(404)
    def do_PUT(self):
        n=int(self.headers.get('Content-Length',0)); store[self.path]=self.rfile.read(n); self.send(201)
http.server.ThreadingHTTPServer(('127.0.0.1',PORT),H).serve_forever()
