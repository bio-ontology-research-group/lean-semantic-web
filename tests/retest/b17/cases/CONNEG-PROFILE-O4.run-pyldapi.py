# Which profile does pyldapi choose when the client lists several (or one that the server only
# reaches through a hierarchy)? Server offers a general profile G and a narrower profile S (S conforms to G).
import sys
from pyldapi import Renderer, Profile
G, S, X = "http://example.org/prof/general", "http://example.org/prof/specific", "http://example.org/prof/unknown-narrower"
class Req:
    def __init__(self, accept_profile=None, qsa=None):
        self.headers = {"Accept-Profile": accept_profile} if accept_profile else {}
        self.query_params = {"_profile": qsa} if qsa else {}
class R(Renderer):
    def render(self): pass
def chosen(accept_profile=None, qsa=None):
    profiles = {
      "general": Profile(G, "General", "general profile", ["text/turtle"], "text/turtle"),
      "specific": Profile(S, "Specific", "narrower profile, conforms to general", ["text/turtle"], "text/turtle"),
    }
    r = R(Req(accept_profile, qsa), "http://example.org/res", profiles, "general")
    return r.profile, r.vf_error
cases = {
 "1 client lists G then S (equal q)":            f'<{G}>, <{S}>',
 "2 client lists S then G (equal q)":            f'<{S}>, <{G}>',
 "3 G with q=0.2, S with q=0.9":                 f'<{G}>;q=0.2, <{S}>;q=0.9',
 "4 S with q=0.2, G with q=0.9":                 f'<{S}>;q=0.2, <{G}>;q=0.9',
 "5 only unknown narrower profile X":            f'<{X}>',
 "6 X first, then G":                            f'<{X}>, <{G}>',
 "7 X first, then S":                            f'<{X}>, <{S}>',
}
import pyldapi
print("pyldapi", getattr(pyldapi,"__version__","4.2"))
for k, v in cases.items():
    try:
        print(f"{k:45s} Accept-Profile: {v}\n    -> chosen token: {chosen(v)}")
    except Exception as e:
        print(k, "ERROR", type(e).__name__, e)
