import CorrelationClustering.AstraCramer

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}

def price (u : ℕ) := fee u + scalarFee u

theorem vector_le {w u : ℕ} (all : ∀ j, j ∈ xs) {A : Elim.Mat κ} {a : κ → ℚ}
    (h : Elim.Systems xs w A a) (le : w ≤ u) :
    (vector xs w A a).2 ≤ Elim.batch xs A a * price u := by
  have n : xs.length ≤ Elim.batch xs A a := by
    simp only [Elim.batch,Elim.measure,Elim.table_size]
    exact (show xs.length ≤ xs.length^2 by nlinarith).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  rw [vector_eq all h,price,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (fee_mono le))
    (Nat.mul_le_mul n (scalar_mono le))

/-- The state update uses a cached binary Cramer direction. The charge
records the determinant and quotient arithmetic only. -/
def move (ks : List κ) (w : ℕ) (S : Cut.State κ) (a : Cut.Vec κ) : Cut.State κ × ℕ :=
  let v := vector ks w S.P a
  let f := Cut.factor (a ⬝ᵥ v.1)
  let t := Cut.step (Fintype.card κ)
  (⟨(Elim.table ks (Cut.narrow S.P (f • a) t)).1,
    (Elim.store ks 0 (S.c + t • (f • v.1))).1⟩,v.2)

def runCuts (ks : List κ) (M : ℕ) (sep : Cut.Vec κ → Option (Cut.Vec κ)) :
    ℕ → ℕ → Cut.State κ → Option (Cut.Vec κ) × ℕ
  | 0, _, _ => (none,0)
  | k+1, i, S =>
    match sep S.c with
    | none => (some S.c,0)
    | some a => if a = 0 then (none,0) else
        let z := move ks (Cut.dirBits (Fintype.card κ) M i) S a
        let out := runCuts ks M sep k (i+1) z.1
        (out.1,z.2+out.2)

theorem runCuts_spec (all : ∀ j, j ∈ xs) (M : ℕ) (sep : Cut.Vec κ → Option (Cut.Vec κ))
    (k i u : ℕ) (S : Cut.State κ) (path : Elim.Stages xs M sep k i S)
    (cap : ∀ l ≤ i+k, Cut.dirBits (Fintype.card κ) M l ≤ u) :
    (runCuts xs M sep k i S).1 = Elim.loop xs sep k S ∧
    (runCuts xs M sep k i S).2 ≤ Elim.cutCost xs sep k S * price u := by
  induction k generalizing i S with
  | zero => simp [runCuts,Elim.loop,Elim.cutCost]
  | succ k ih =>
    cases hit : sep S.c with
    | none => simp [runCuts,Elim.loop,Elim.cutCost,hit]
    | some a =>
      by_cases ne : a = 0
      · simp [runCuts,Elim.loop,Elim.cutCost,hit,ne]
      rw [Elim.Stages] at path
      obtain ⟨step,tail⟩ := path.2 a hit ne
      let w := Cut.dirBits (Fintype.card κ) M i
      have h : Elim.Systems xs w S.P a := step.1
      have eq : (move xs w S a).1 = Elim.advance xs S a := by
        simp only [move,vector_eq all h,Elim.advance]
      have work : (move xs w S a).2 ≤ Elim.batch xs S.P a * price u :=
        vector_le all h (cap i (by omega))
      obtain ⟨same,le⟩ := ih (i+1) _ tail (fun l hl => cap l (by omega))
      unfold w at eq work
      simp only [runCuts,Elim.loop,Elim.cutCost,hit,if_neg ne,eq,same,add_mul]
      exact ⟨trivial,Nat.add_le_add work le⟩

#print axioms runCuts_spec
end CorrelationClustering.Astra.Exec.Bits
