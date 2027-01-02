; forall x. exists y. a[x + y] = 1 holds for a = [0, 1, 0, 0]: y = 1 - x.
; The read a[0] must not yield the instantiation term 0 - y, which the
; inner exists would capture, giving the false instance exists y. a[0] = 1.
(declare-fun a () (Array (_ BitVec 2) (_ BitVec 1)))
(assert (= (select a #b00) #b0))
(assert (= (select a #b01) #b1))
(assert (= (select a #b10) #b0))
(assert (= (select a #b11) #b0))
(assert (forall ((x (_ BitVec 2))) (exists ((y (_ BitVec 2))) (= (select a (bvadd x y)) #b1))))
(check-sat)
