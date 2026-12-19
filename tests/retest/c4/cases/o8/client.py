import http.client,sys
c=http.client.HTTPConnection('127.0.0.1',18088); c.request('GET','/x'); r=c.getresponse()
b=r.read(); print(sys.version.split()[0], 'status',r.status,'bytes read',len(b)); print(repr(b))
