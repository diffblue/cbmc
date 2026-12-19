; a[i + k + 1] is zero for i below n > 0, but a[k + 1] is not: the read
; a[k + 1] gives the instance i = 0, which is false.
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(declare-fun k () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)))
  (=> (bvult i n) (= (select a (bvadd i k #x01)) #x00))))
(assert (bvult #x00 n))
(assert (not (= (select a (bvadd k #x01)) #x00)))
(check-sat)
