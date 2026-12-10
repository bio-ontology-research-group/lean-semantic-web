# PRD O3: If Or(p(c) q(c)) Then Assert(r(...)) -- one rule with Or vs the two rules of the 4.2.2 normalisation.
# Both p(a) and q(a) hold. Count how often the action runs.
import clips
env = clips.Environment()
env.build('(deftemplate p (slot x))')
env.build('(deftemplate q (slot x))')
env.build('(deftemplate fired (slot rule) (slot n))')
# one rule with an OR conditional element
env.build('''(defrule R-or
  (or (p (x ?x)) (q (x ?x)))
  =>
  (assert (fired (rule R-or) (n (gensym*)))))''') if False else None
env.build('(defglobal ?*cnt-or* = 0)')
env.build('(defglobal ?*cnt-split* = 0)')
env.build('''(defrule R-or
  (or (p (x ?x)) (q (x ?x)))
  =>
  (bind ?*cnt-or* (+ ?*cnt-or* 1)))''')
env.build('''(defrule R-split-1 (p (x ?x)) => (bind ?*cnt-split* (+ ?*cnt-split* 1)))''')
env.build('''(defrule R-split-2 (q (x ?x)) => (bind ?*cnt-split* (+ ?*cnt-split* 1)))''')
env.assert_string('(p (x a))')
env.assert_string('(q (x a))')
env.run()
print('CLIPS', clips.__version__ if hasattr(clips,'__version__') else '', 'activations of single rule with (or ...):', env.eval('?*cnt-or*'), '; of the two split rules together:', env.eval('?*cnt-split*'))
