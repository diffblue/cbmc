; forall x. x = 0 is false, with the witness x = 1. The Skolem constant for it
; must not be a symbol of the formula: the symbol below has the name that
; boolbvt::fresh_binding gives the second fresh variable for x.
(declare-fun |boolbvt::scope::2::x| () (_ BitVec 2))
(assert (= |boolbvt::scope::2::x| #b00))
(assert (not (forall ((x (_ BitVec 2))) (= x #b00))))
(check-sat)
