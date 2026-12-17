import http.server, sys, os
# serves cases/XRDF-17: /nocharset/<f> -> "text/turtle", /charset/<f> -> "text/turtle; charset=utf-8"; logs the Accept header
root=sys.argv[1]
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        kind,_,name=self.path.strip('/').partition('/')
        ct={'nocharset':'text/turtle','charset':'text/turtle; charset=utf-8'}.get(kind)
        p=os.path.join(root,name)
        if ct is None or not os.path.isfile(p): self.send_response(404); self.end_headers(); return
        b=open(p,'rb').read(); self.send_response(200); self.send_header('Content-Type',ct); self.send_header('Content-Length',str(len(b))); self.end_headers(); self.wfile.write(b)
    def log_message(self,*a): print(self.path, '->', 'served', flush=True)
srv=http.server.HTTPServer(('127.0.0.1',0),H); open(os.path.join(os.environ['TMPDIR'],'port'),'w').write(str(srv.server_address[1])); srv.serve_forever()
