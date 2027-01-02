; exists b. let b = b in b holds: the value of the let is the b of the exists,
; not the declared b, which is false.
(declare-fun b () Bool)
(assert (not b))
(assert (exists ((b Bool)) (let ((b b)) b)))
(check-sat)
