; an error in a command that does not assert anything does not drop
; assertions
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(get-model)
(assert (= x #x01))
(check-sat)
