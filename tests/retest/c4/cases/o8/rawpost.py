import socket,sys,time
port=int(sys.argv[1]); path=sys.argv[2]
body=open('cases/o8/post-body.txt','rb').read()
req=(f"POST {path} HTTP/1.1\r\nHost: localhost:{port}\r\nContent-Type: text/plain\r\nSlug: shoppinglist.txt\r\nContent-Length: 47\r\nConnection: close\r\n\r\n").encode()+body
print('body bytes sent',len(body),'declared 47')
s=socket.create_connection(('127.0.0.1',port)); s.settimeout(8); s.sendall(req)
t=time.time(); data=b''
try:
    while True:
        d=s.recv(65536)
        if not d: break
        data+=d
except Exception as e: print('client wait ended:',type(e).__name__,'after %.1fs'%(time.time()-t))
print(data.decode(errors='replace')[:300] or '(no response bytes)')
