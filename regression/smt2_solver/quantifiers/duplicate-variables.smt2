; The second x binds the x of the body, which has 8 bits: x = #x0f.
(assert (exists ((x (_ BitVec 4)) (x (_ BitVec 8))) (= (bvnot x) #xf0)))
(check-sat)
