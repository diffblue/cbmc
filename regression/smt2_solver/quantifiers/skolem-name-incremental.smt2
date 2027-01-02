; forall x. x = 0 is false, with the witness x = 1. The symbol declared after
; the first check has the name that boolbvt::fresh_binding gives the second
; fresh variable for x: it must not be the Skolem constant for the quantifier.
(assert (not (forall ((x (_ BitVec 2))) (= x #b00))))
(check-sat)
(declare-fun |boolbvt::scope::2::x| () (_ BitVec 2))
(assert (= |boolbvt::scope::2::x| #b00))
(check-sat)
