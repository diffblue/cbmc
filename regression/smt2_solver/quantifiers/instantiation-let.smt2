; The elements of a below n > 3 are zero, but a[3] is not: the read a[3]
; gives the instance i = 3, which is false.
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)))
  (=> (bvult i n) (let ((e (select a i))) (= e #x00)))))
(assert (bvult #x03 n))
(assert (not (= (select a #x03) #x00)))
(check-sat)
