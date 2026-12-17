import CorrelationClustering.AstraBoxSparse

namespace CorrelationClustering.Astra.UnitBox

abbrev FrontRow := List ℕ × List ℕ

def frontIndex (n x y : ℕ) := x*(n*(n*n))+(y*(n*n)+(x*n+y))

def frontBlock (n B x : ℕ) (a : FrontRow) : List SparseRow :=
  ([(a.1.map (fun y => ((1:ℤ),frontIndex n x y)),(B : ℤ)),
   (a.2.map (fun y => (-1,frontIndex n x y)),(B : ℤ) - a.2.length)] : List SparseRow) ++
    (List.range n).map fun y => ([((1:ℤ),frontIndex n x y)],(1:ℤ))

def frontRows (as : List FrontRow) (B : ℕ) :=
  (List.range as.length).flatMap fun x => frontBlock as.length B x (as[x]?.getD ([],[]))

def FrontOK (as : List FrontRow) (ts : List SparseTrial) :=
  ∀ b t, ts[b]? = some t →
    t.rows = frontRows as b ++ t.rows.drop (as.length * (as.length+2))

theorem front_length (as : List FrontRow) (B : ℕ) :
    (frontRows as B).length = as.length*(as.length+2) := by
  suffices ∀ xs : List ℕ, (xs.flatMap fun x => frontBlock as.length B x
      (as[x]?.getD ([],[]))).length = xs.length*(as.length+2) by
    simpa only [frontRows,List.length_range] using this (List.range as.length)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [frontBlock]
    omega

#print axioms front_length
end CorrelationClustering.Astra.UnitBox
