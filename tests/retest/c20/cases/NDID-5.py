from urllib.parse import urlparse
import sys
vm="https://controller.example/123#key-456"; doc="https://controller.example/123"
f=urlparse(vm).fragment
print("python urllib fragment:",repr(f),"-> doc id + fragment =",doc+f)
