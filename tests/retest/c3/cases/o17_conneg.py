import sys
from urllib.parse import quote
import connegp
from pyldapi.renderer import Renderer
from pyldapi.profile import Profile

class Req:
    def __init__(self, qp, headers=None):
        self.query_params = qp; self.headers = headers or {}

class R(Renderer):
    def render(self): pass

profiles = {
  'prof-01': Profile('http://example.org/profile/one', 'One', 'c', ['text/turtle'], 'text/turtle'),
  'prof-02': Profile('http://example.org/profile/two', 'Two', 'c', ['text/turtle'], 'text/turtle'),
}
cases = [
 ('token', 'prof-02'),
 ('uri in angle brackets', '<http://example.org/profile/two>'),
 ('uri in angle brackets, percent-encoded', quote('<http://example.org/profile/two>', safe='')),
 ('uri without angle brackets', 'http://example.org/profile/two'),
 ('list: unknown token, then uri', 'nosuch,<http://example.org/profile/two>'),
]
print("connegp", getattr(connegp,'__version__','?'))
for label, v in cases:
    print("== _profile value (%s): %s" % (label, v))
    try:
        p = connegp.ProfileQsaParser(v)
        print("   connegp.ProfileQsaParser: valid=%s profiles=%s" % (p.valid, p.profiles))
    except Exception as e:
        print("   connegp.ProfileQsaParser: EXCEPTION %s %s" % (type(e).__name__, e))
    try:
        r = R(Req({'_profile': v}), 'http://example.org/resource/a', profiles, 'prof-01')
        print("   pyldapi Renderer chose profile token:", r.profile, "(default is prof-01)")
    except Exception as e:
        print("   pyldapi Renderer: EXCEPTION %s %s" % (type(e).__name__, e))
