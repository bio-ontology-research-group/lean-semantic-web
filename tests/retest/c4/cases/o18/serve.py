import http.server,sys,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(s):
        b=open('id.jsonld','rb').read(); s.send_response(200); s.send_header('Content-Type','application/ld+json'); s.send_header('Content-Length',str(len(b))); s.end_headers(); s.wfile.write(b)
    def log_message(s,*a): print('doc fetched:',s.path,flush=True)
http.server.HTTPServer(('127.0.0.1',18090),H).serve_forever()
