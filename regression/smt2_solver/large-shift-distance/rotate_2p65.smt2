(set-logic QF_BV)
(declare-const x (_ BitVec 7))
; 2^65 is 4 modulo 7
(assert (not (= ((_ rotate_left 36893488147419103232) x) ((_ rotate_left 4) x))))
(check-sat)
