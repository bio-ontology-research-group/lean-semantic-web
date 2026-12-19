import socket,sys
s=socket.socket(); s.setsockopt(socket.SOL_SOCKET,socket.SO_REUSEADDR,1)
s.bind(('127.0.0.1',int(sys.argv[1]))); s.listen(5)
raw=open(sys.argv[2],'rb').read()
while True:
    c,_=s.accept(); c.settimeout(2)
    try: c.recv(65536)
    except Exception: pass
    c.sendall(raw); c.shutdown(socket.SHUT_WR); 
    try: c.recv(10)
    except Exception: pass
    c.close()
