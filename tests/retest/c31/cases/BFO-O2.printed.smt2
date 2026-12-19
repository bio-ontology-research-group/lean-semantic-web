; order.cl, comment 'precedes is antisymmetric [hew-1]', formula as printed:
;   (forall (a b) (if (precedes a b) (not (precedes b a))))
(set-logic UF)
(declare-sort U 0)
(declare-fun precedes (U U) Bool)
(declare-const c U)
(assert (forall ((a U) (b U)) (=> (precedes a b) (not (precedes b a)))))
; probe: does the axiom allow something to precede itself (allowed by antisymmetry, forbidden by asymmetry)?
(push)
(assert (precedes c c))
(echo "printed formula + (precedes c c):")
(check-sat)
(pop)
