; a has 16-bit indices and the variable 8 bits. The elements of a below n are
; zero, e < n, but a[e] is not zero: the read of a at the zero extension of e
; gives the instance i = e, which is false.
(declare-fun a () (Array (_ BitVec 16) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(declare-fun e () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)))
  (=> (bvult i n) (= (select a ((_ zero_extend 8) i)) #x00))))
(assert (bvult e n))
(assert (not (= (select a ((_ zero_extend 8) e)) #x00)))
(check-sat)
