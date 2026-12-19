from email.message import Message
import sys
for s in [" application/td+json","application/td+json"]:
    m=Message(); m["Content-Type"]=s
    print("python stdlib email.message", sys.version.split()[0], repr(s), "-> get_content_type:", m.get_content_type())
