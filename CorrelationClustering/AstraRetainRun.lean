import CorrelationClustering.AstraRetainLayer
import CorrelationClustering.AstraSourceRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainExecute {xs : List (Fin n)} (nd : xs.Nodup) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → Retained n
  | 0, _, _, _, _ => (⟨⟨[],id⟩,Nat.zero_le _⟩,0)
  | r+1, S, K, Z, w =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    retainLayer nd get S m p.1 p.2.1 k M
      (fun P => retainExecute nd B k r P p.2.1 p.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        retainExecute nd B k r A l p.2.2 (Mix.prepare xs w d tree l).1)

theorem retainExecute_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    flagBound xs.length (retainView (retainExecute nd B k s S K Z w))
      (indexedExecute xs B k s S K Z w) := by
  induction s generalizing S K Z w with
  | zero => rw [retainExecute,indexedExecute]; exact ⟨rfl,Nat.zero_le _⟩
  | succ r ih =>
    rw [retainExecute,indexedExecute]
    apply retainLayer_spec all nd
    · intro i j
      have : k ≤ k*(2*k) := by
        cases k with
        | zero => simp
        | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    · exact fun P => ih P _ _ w
    · intro A qs tree
      refine ⟨(ih A _ _ _).1,?_⟩
      exact (ih A _ _ _).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

#print axioms retainExecute_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainFinish (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  retainExecute (List.nodup_finRange n) B p.1 r xs.toFinset 1 p.2 read

theorem retainFinish_spec (B r : ℕ) (read : Query (Fin n)) :
    flagBound n (retainView (retainFinish B r read)) (indexedFinish (List.finRange n) B r read) := by
  have t := retainExecute_spec (by simp) (List.nodup_finRange n) B
    (startWord (List.finRange n).length r).1.1 r (List.finRange n).toFinset
    1 (startWord (List.finRange n).length r).1.2 read
  simp only [flagBound,retainFinish,indexedFinish,List.length_finRange] at t ⊢
  exact ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

#print axioms retainFinish_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : Retained n :=
  let stop : Retained n := (⟨⟨[],id⟩,Nat.zero_le _⟩,0)
  match (searchDB db r h n le_rfl).1 with
  | none => stop
  | some a =>
    if n = 0 then stop
    else if a.B = 0 then
      (⟨(sourceZero (List.finRange n) a.read).1,
        ((sourceZero_spec (List.finRange n) a.read).2.trans List.length_finRange).le⟩,0)
    else retainFinish a.B r a.read

theorem retainDispatch_spec [inst : DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    flagBound n (retainView (retainDispatch db r h)) (indexedDispatch db r h) := by
  have de : inst = sourceEq n := Subsingleton.elim _ _
  subst inst
  dsimp only [retainDispatch,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some a =>
    by_cases hn : n = 0
    · simp only [hn,if_true]; exact ⟨rfl,Nat.zero_le _⟩
    simp only [hn,if_false]
    by_cases hz : a.B = 0
    · simp only [hz,if_true]; exact ⟨rfl,Nat.zero_le _⟩
    simp only [hz,if_false]
    have t := retainFinish_spec a.B r a.read
    exact ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩

#print axioms retainDispatch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainDriver (G : SignedGraph (Fin n)) (r : ℕ) :=
  @retainDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem retainDriver_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    flagBound n (retainView (retainDriver G r)) (indexedRun G r) := by
  have t := @retainDispatch_spec n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  refine ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  dsimp only [indexedRun]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))

#print axioms retainDriver_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
