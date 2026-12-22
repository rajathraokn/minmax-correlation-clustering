import Polylog.VolumeRun

/-! A cap on the final ledger also suffices at every prefix of a batch. Both counters are compared separately, with no invariant on vertices outside the graph. -/

namespace Polylog.Fund.Tally
open Finset Anchor Windows Shared
open Bare (Job collect)

section
variable {V I : Type}

def Below (s t : Ledger V) :=
  ∀ v, s.entries v ≤ t.entries v ∧ s.payments v ≤ t.payments v

theorem Below.refl (s : Ledger V) : Below s s := fun _ => ⟨le_rfl,le_rfl⟩

theorem Below.trans {s t b : Ledger V} (h : Below s t) (k : Below t b) : Below s b :=
  fun v => ⟨(h v).1.trans (k v).1,(h v).2.trans (k v).2⟩

def Grows (g : Job V) := ∀ s, Below s (g s).2

variable [DecidableEq I] (g : I → Job V)

theorem grows_collect (ok : ∀ i, Grows (g i)) (l : List I) (s : Ledger V) :
    Below s (collect g l s).2 := by
  induction l generalizing s with
  | nil => exact Below.refl _
  | cons i l ih => exact (ok i s).trans (ih (g i s).2)

theorem collect_split (pre post : List I) (s : Ledger V) :
    (collect g (pre ++ post) s).2 = (collect g post (collect g pre s).2).2 := by
  induction pre generalizing s with
  | nil => rfl
  | cons i pre ih => exact ih (g i s).2

theorem collect_cap (ok : ∀ i, Grows (g i)) (pre post : List I) (s b : Ledger V)
    (cap : Below (collect g (pre ++ post) s).2 b) :
    Below (collect g pre s).2 b := by
  rw [collect_split] at cap
  exact (grows_collect g ok post _).trans cap
end

/-! Only the fresh deposit changes counters outside the recursive calls. Every other operation threads the same ledger. -/

section
variable {V I : Type} [DecidableEq V] (P : Plan V)

theorem grows_turn [DecidableEq I] (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (l : List I) (new : I × ℕ → Finset V → Job V)
    (ok : ∀ i X, Grows (new i X)) (s : Ledger V) :
    Below s (Bare.turn P order Q W Z l new s).2 := by
  let w := Q.scheduled W Z l s P.L P.R
  let t := s.post (Q.pool Z) (Q.book W) w
  have dep : Below s t := fun v => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  exact dep.trans (grows_collect (fun i => new i (Q.child W w Z i))
    (fun i => ok i _) w t)

theorem grows_pick (D : Page V) (new : ℕ → V → V → ℕ → Finset V → Job V)
    (ok : ∀ j c v i X, Grows (new j c v i X))
    (U : Finset V) (f : Slot → V → ℕ) (Z : Finset V) (s : Ledger V) :
    Below s (Bare.pick P D new U f Z s).2 := by
  unfold Bare.pick
  cases h : D.T.select Z with
  | none => exact Below.refl _
  | some a =>
    rcases a with ⟨j,x,c⟩
    exact grows_turn P _ _ _ _ _ _ (fun i X => ok j c _ i.2 X) _

omit [DecidableEq V] in
theorem grows_loop (play : Rounds.Step V (Ledger V)) (ok : ∀ X s, Below s (play X s).2)
    (n : ℕ) (Z : Finset V) (s : Ledger V) : Below s (Rounds.run play n Z s).2 := by
  induction n generalizing Z s with
  | zero => exact Below.refl _
  | succ n ih =>
    rw [Rounds.run]
    split
    · exact Below.refl _
    · exact (ok Z s).trans (ih (Rounds.rest Z (play Z s).1) (play Z s).2)
end

/-! The growth and label estimates require neither a valid page nor a successful reader. The count of unpeeled vertices bounds labels even outside the call domain. -/

section
variable {V : Type}

theorem loop_label (play : Rounds.Step V (Ledger V)) (n : ℕ) (U : Finset V) (s : Ledger V)
    (v : V) : (Rounds.run play n U s).1 v ≤ n := by
  induction n generalizing U s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Rounds.run]
    split
    · exact Nat.zero_le _
    · change (if (play U s).1 v then 0 else
        (Rounds.run play n (Rounds.rest U (play U s).1) (play U s).2).1 v + 1) ≤ n+1
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _)

variable [DecidableEq V] (P : Plan V)

theorem run_label (d : Blueprint V) (U : Finset V) (s : Ledger V) (v : V) :
    (Bare.run P d U s).1 v ≤ U.card := by
  cases d with
  | leaf => exact Nat.zero_le _
  | branch D old fresh =>
    rw [Bare.run,Bare.node]
    exact loop_label _ _ _ _ _

theorem grows_node (D : Page V) (prior : ℕ → Finset V → Job V)
    (new : ℕ → V → V → ℕ → Finset V → Job V) (old : ∀ j X, Grows (prior j X))
    (fresh : ∀ j c v i X, Grows (new j c v i X)) (U : Finset V) :
    Grows (Bare.node P D prior new U) := by
  intro s
  let M := Blueprint.blank D
  let g := fun j => prior j (M.domain U j)
  let z := collect g (M.oldList U) s
  have first := grows_collect g (fun j => old j _) (M.oldList U) s
  exact first.trans (grows_loop (Bare.pick P D new U z.1)
    (grows_pick P D new fresh U z.1) U.card U z.2)

theorem grows_run (d : Blueprint V) (U : Finset V) : Grows (Bare.run P d U) := by
  induction d generalizing U with
  | leaf => exact fun s => Below.refl s
  | branch D old fresh ho hn =>
    rw [Bare.run]
    exact grows_node P D _ _ ho hn U
end

end Polylog.Fund.Tally
