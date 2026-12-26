; exists x. let x = x in x = 1 holds: the value of the let is the x of the
; exists, not the declared x, which is 0.
(declare-fun x () (_ BitVec 8))
(assert (= x #x00))
(assert (exists ((x (_ BitVec 8))) (let ((x x)) (= x #x01))))
(check-sat)
