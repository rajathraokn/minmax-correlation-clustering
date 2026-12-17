import CorrelationClustering.AstraPivotStore
import CorrelationClustering.AstraIndexFee

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- A state snapshot, even at an exhausted or accepting node. For each
potential scan load, reserve another transfer of the entire center. -/
def stateStore (ks : List κ) (m : ℕ) (S : Cut.State κ) :=
  (shuttle ks (rowsOf ks (encodeMat S.P))).2 +
    (scanLoads ks.length m + 1)*(transferVector ks S.c).2

def stateBound (l m u : ℕ) := l^2*fee u + (scanLoads l m+1)*(l*fee u)

omit [DecidableEq κ] in
theorem stateStore_le (ks : List κ) (m : ℕ) {M i u : ℕ} {S : Cut.State κ}
    (path : Elim.StateWidth M i S)
    (hc : Cut.centerBits (Fintype.card κ) M i ≤ u)
    (hp : Cut.inputBits (Fintype.card κ) M i ≤ u) :
    stateStore ks m S ≤ stateBound ks.length m u :=
  Nat.add_le_add (shuttle_cost ks S.P (fun j k => (path.2 j k).mono hp))
    (Nat.mul_le_mul_left _ (transferVector_spec ks S.c (fun j => (path.1 j).mono hc)).2)

def statePath (ks : List κ) (m : ℕ) (sep : Cut.Vec κ → Option (Cut.Vec κ)) :
    ℕ → Cut.State κ → ℕ
  | 0, S => stateStore ks m S
  | t+1, S =>
    stateStore ks m S + match sep S.c with
    | none => 0
    | some a => if a = 0 then 0 else statePath ks m sep t (Elim.advance ks S a)

theorem statePath_le (ks : List κ) (m M : ℕ) (sep : Cut.Vec κ → Option (Cut.Vec κ))
    (t i u : ℕ) (S : Cut.State κ) (path : Elim.Stages ks M sep t i S)
    (cap : ∀ j ≤ i+t, Cut.centerBits (Fintype.card κ) M j ≤ u ∧
      Cut.inputBits (Fintype.card κ) M j ≤ u) :
    statePath ks m sep t S ≤ (t+1)*stateBound ks.length m u := by
  induction t generalizing S i with
  | zero =>
    rw [statePath,zero_add,one_mul]
    rw [Elim.Stages] at path
    exact stateStore_le ks m path (cap i le_rfl).1 (cap i le_rfl).2
  | succ t ih =>
    rw [Elim.Stages] at path
    obtain ⟨hc,hp⟩ := cap i (by omega)
    rw [statePath,Nat.succ_mul (t+1),add_comm _ (stateBound _ _ _)]
    refine Nat.add_le_add (stateStore_le ks m path.1 hc hp) ?_
    cases hit : sep S.c with
    | none => exact Nat.zero_le _
    | some a =>
      by_cases ne : a = 0
      · simp [ne]
      simp only [if_neg ne]
      exact ih (i+1) _ (path.2 a hit ne).2 (fun j hj => cap j (by omega))

#print axioms stateStore_le
#print axioms statePath_le
end CorrelationClustering.Astra.Exec.Bits
