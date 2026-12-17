import http.server, sys, os
root = sys.argv[1]; port = int(sys.argv[2])
class H(http.server.SimpleHTTPRequestHandler):
    def __init__(s,*a,**k): super().__init__(*a, directory=root, **k)
    def log_message(s, fmt, *a): sys.stdout.write("REQUEST %s %s -> %s\n" % (s.command, s.path, a[1] if len(a)>1 else '')); sys.stdout.flush()
http.server.ThreadingHTTPServer(("127.0.0.1", port), H).serve_forever()
