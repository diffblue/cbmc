; The read of the Boolean element a[0] must give an instance of the forall.
(declare-fun a () (Array (_ BitVec 32) Bool))
(assert (forall ((j (_ BitVec 32))) (select a j)))
(assert (not (select a #x00000000)))
(check-sat)
