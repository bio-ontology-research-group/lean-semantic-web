# PRD O2: If Not(Exists ?x p(?x)) Then ...   in the fact base {p(john)}.  Appendix 12 / intended reading: condition false, rule does not fire.
# Literal Sec. 2.2.1 reading (sigma may bind the quantified ?x to a constant c with p(c) not in the fact base): condition satisfied, rule fires.
import clips
env = clips.Environment()
env.build('(deftemplate p (slot x))')
env.build('(defglobal ?*n* = 0)')
env.build('(defrule R (not (p (x ?x))) => (bind ?*n* (+ ?*n* 1)))')
env.assert_string('(p (x john))')
env.run()
print('CLIPS: rule with (not (p (x ?x))) over {p(john)} fired', env.eval('?*n*'), 'time(s)')
