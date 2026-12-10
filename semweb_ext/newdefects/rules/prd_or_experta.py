# PRD O3 on experta (Python Rete, CLIPS-like): single rule with OR vs two split rules.
from experta import *
class P(Fact): pass
class Q(Fact): pass
class Eng(KnowledgeEngine):
    def __init__(self): super().__init__(); self.cnt_or = 0; self.cnt_split = 0
    @Rule(OR(P(x=MATCH.x), Q(x=MATCH.x)))
    def r_or(self, x): self.cnt_or += 1
    @Rule(P(x=MATCH.x))
    def s1(self, x): self.cnt_split += 1
    @Rule(Q(x=MATCH.x))
    def s2(self, x): self.cnt_split += 1
e = Eng(); e.reset(); e.declare(P(x='a')); e.declare(Q(x='a')); e.run()
print('experta single rule with OR fired', e.cnt_or, 'times; two split rules fired', e.cnt_split, 'times in total')
