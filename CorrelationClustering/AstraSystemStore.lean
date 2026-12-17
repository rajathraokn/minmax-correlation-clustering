import CorrelationClustering.AstraStreamBatch

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k w u : ℕ}

def transferVector (ks : List κ) (a : κ → ℚ) :=
  let v := ks.map fun i => (i,word (a i))
  let s := putSeries putFraction v []
  ((takeSeries takeFraction ks s).1,3*s.length+2*ks.length)

omit [DecidableEq κ] in
theorem transferVector_spec (ks : List κ) (a : κ → ℚ) (h : ∀ i, Width w (a i)) :
    let z := transferVector ks a
    z.1 = ks.map (fun i => (i,word (a i))) ∧ z.2 ≤ ks.length * fee w := by
  have cap : (putSeries putFraction (ks.map fun i => (i,word (a i))) []).length ≤
      ks.length*(4*w+7) := series_length _ ks (fun i => word (a i)) (fun i => putFraction_length (h i)) []
  have bound := Nat.mul_le_mul_left ks.length (streamFee w)
  rw [mul_add,← mul_assoc,mul_comm ks.length 3,mul_assoc] at bound
  refine ⟨congrArg Prod.fst (series_spec ks (fun i => word (a i)) (fun _ => takeFraction_spec _) []),?_⟩
  simp only [transferVector]
  omega

def systemStore (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  streamBatch ks cmp w A a + (shuttle ks (rowsOf ks (encodeMat A))).2 + (transferVector ks a).2

theorem batch_room (ks : List κ) (A : Elim.Mat κ) (a : κ → ℚ) :
    ks.length^2 ≤ Elim.batch ks A a ∧ ks.length ≤ Elim.batch ks A a := by
  have len : ks.length^2 ≤ Elim.batch ks A a := by
    simp only [Elim.batch,Elim.measure,Elim.table_size]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact ⟨len,(show ks.length ≤ ks.length^2 by nlinarith).trans len⟩

variable [Fintype κ] {A : Elim.Mat κ} {a : κ → ℚ}

theorem systemStore_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (h : Elim.Systems ks w A a) (le : w ≤ u) :
    systemStore ks cmp w A a ≤ 3 * (Elim.batch ks A a * fee u) := by
  have base := h.1
  rw [Elim.table_eq all] at base
  have v (j : κ) : Width w (a j) := by
    have path := h.2 j
    rw [Elim.table_eq all] at path
    simpa only [Matrix.updateCol_self] using (first_width path).2 j j
  have work := streamBatch_le all ok h
  rw [priced_eq all ok,cramerWords_eq all h] at work
  have grow := fee_mono le
  have b := work.trans (Nat.mul_le_mul_left _ grow)
  obtain ⟨grid,vec⟩ := batch_room ks A a
  have g := (shuttle_cost ks A (first_width base).2).trans (Nat.mul_le_mul grid grow)
  have f := (transferVector_spec ks a v).2.trans (Nat.mul_le_mul vec grow)
  unfold systemStore
  omega

#print axioms transferVector_spec
#print axioms systemStore_le
end CorrelationClustering.Astra.Exec.Bits
