import CorrelationClustering.AstraUnitBox

namespace CorrelationClustering.Astra.UnitBox

/-- A position list for each inequality indicates which accepted
steps reverse its sign. Empty lists leave inequalities untouched. -/
structure Policy where
  base : Question
  slots : Fin base.rows → List ℕ

def active (js : List ℕ) (bits : List Bool) :=
  js.any fun j => (bits.drop j).head?.getD false

def factor (js : List ℕ) (bits : List Bool) : ℤ :=
  if active js bits then -1 else 1

/-- History is newest first. Include the current tentative decision. -/
def propose (p : Policy) (h : List Bool) : Question :=
  let v := (true::h).reverse
  ⟨p.base.rows,p.base.cols,
    Matrix.of fun i j => factor (p.slots i) v * p.base.coeff i j,
    fun i => factor (p.slots i) v * p.base.rhs i⟩

noncomputable def decisions (p : Policy) : ℕ → List Bool → List Bool
  | 0, h => h
  | k+1, h => decisions p k (answer (propose p h)::h)

theorem decisions_length (p : Policy) (k : ℕ) (h : List Bool) :
    (decisions p k h).length = k+h.length := by
  induction k generalizing h with
  | zero => simp [decisions]
  | succ k ih =>
    rw [decisions,ih,List.length_cons]
    omega

#print axioms decisions_length
end CorrelationClustering.Astra.UnitBox
