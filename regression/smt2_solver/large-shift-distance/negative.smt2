; a constant distance whose top bit is set is read as unsigned, as in the
; symbolic path
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const n (_ BitVec 8))
(assert (= n #xff))
(assert (not (= (bvshl x #xff) (bvshl x n))))
(check-sat)
