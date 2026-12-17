import CorrelationClustering.AstraSystemStore

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ : Type*} [DecidableEq κ] [Fintype κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k : ℕ}

def moveStore (ks : List κ) (cmp : κ → κ → Bool × ℕ) (M i : ℕ)
    (S : Cut.State κ) (a : Cut.Vec κ) :=
  systemStore ks cmp (Cut.dirBits (Fintype.card κ) M i) S.P a +
    (transferVector ks S.c).2 + (transferVector ks (Elim.direction ks S.P a).1).2

theorem moveStore_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    {M i u : ℕ} {S : Cut.State κ} {a : Cut.Vec κ}
    (state : Elim.StateWidth M i S) (step : Elim.CutWidth ks M i S a)
    (hc : Cut.centerBits (Fintype.card κ) M i ≤ u)
    (hd : Cut.dirBits (Fintype.card κ) M i ≤ u) :
    moveStore ks cmp M i S a ≤ 5 * (Elim.batch ks S.P a * fee u) := by
  have sys := systemStore_le all ok step.1 hd
  have len := (batch_room ks S.P a).2
  have c := (transferVector_spec ks S.c state.1).2.trans (Nat.mul_le_mul len (fee_mono hc))
  have v := (transferVector_spec ks _ step.2.1).2.trans (Nat.mul_le_mul len (fee_mono hd))
  unfold moveStore
  omega

def cutStore (ks : List κ) (cmp : κ → κ → Bool × ℕ) (M : ℕ)
    (sep : Cut.Vec κ → Option (Cut.Vec κ)) : ℕ → ℕ → Cut.State κ → ℕ
  | 0, _, _ => 0
  | t+1, i, S =>
    match sep S.c with
    | none => 0
    | some a => if a = 0 then 0 else
        moveStore ks cmp M i S a + cutStore ks cmp M sep t (i+1) (Elim.advance ks S a)

theorem cutStore_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (M : ℕ)
    (sep : Cut.Vec κ → Option (Cut.Vec κ)) (t i u : ℕ) (S : Cut.State κ)
    (path : Elim.Stages ks M sep t i S)
    (cap : ∀ j ≤ i+t, Cut.centerBits (Fintype.card κ) M j ≤ u ∧
      Cut.dirBits (Fintype.card κ) M j ≤ u) :
    cutStore ks cmp M sep t i S ≤ 5 * (Elim.cutCost ks sep t S * fee u) := by
  induction t generalizing i S with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [Elim.Stages] at path
    rw [cutStore,Elim.cutCost]
    cases hit : sep S.c with
    | none => exact Nat.zero_le _
    | some a =>
      by_cases ne : a = 0
      · simp [ne]
      obtain ⟨step,tail⟩ := path.2 a hit ne
      obtain ⟨hc,hd⟩ := cap i (by omega)
      have next := ih (i+1) _ tail (fun j hj => cap j (by omega))
      simp only [if_neg ne,add_mul,mul_add]
      exact Nat.add_le_add (moveStore_le all ok path.1 step hc hd) next

#print axioms moveStore_le
#print axioms cutStore_le
end CorrelationClustering.Astra.Exec.Bits
