# OWL-Time section 4.2 definitions versus the IANA link-relation descriptions of section 6 (same text in the IANA registry).
# Context interval C = (cb,ce), target T = (tb,te).  In 4.2, "C rel T" has T1=C, T2=T.  In section 6, the description
# talks about the TARGET relative to the CONTEXT ("refers to a resource ... that begins before ... the context resource").
import itertools
def s42(rel, c, t):
    cb, ce = c; tb, te = t
    return {"in":        (cb >= tb and ce <= te) and not (cb == tb and ce == te),   # 4.2.29 (with the stated exception for equal ends)
            "overlappedBy": cb > tb and cb < te and ce > te,                         # 4.2.32
            "overlaps":  cb < tb and ce > tb and ce < te}[rel]                      # 4.2.33
def s6(rel, c, t):
    cb, ce = c; tb, te = t
    return {"in":        tb <= cb and te >= ce,                                      # 6.9
            "overlappedBy": tb < cb and te > cb,                                    # 6.12
            "overlaps":  tb < ce and te > ce}[rel]                                  # 6.13
pts = range(4)
ivs = [(a,b) for a in pts for b in pts if a < b]
for rel in ("in","overlappedBy","overlaps"):
    diff = [(c,t) for c in ivs for t in ivs if s42(rel,c,t) != s6(rel,c,t)]
    print(rel, "disagreements:", len(diff), "of", len(ivs)**2, "pairs of proper intervals on 4 time points; first:", diff[:3])
