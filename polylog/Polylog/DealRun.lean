import Polylog.DyeRun

/-! The local turn computes the window schedule and its common deposit before asking any child. Every requested subset lives in the current remaining set. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)

section
variable {V J I : Type} [DecidableEq V] [DecidableEq I] (P : Plan V)

def turn (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (l : List I) (q : I × ℕ → Finset V → Query J V) (s : Ledger V) :=
  let w := Q.scheduled W Z l s P.L P.R
  Dialogue.convert (fun r : (I × ℕ → V → ℕ) × Ledger V =>
    (Q.side W w Z (fun i => rep order (Q.child W w Z i) (r.1 i)),r.2))
    (gather (fun i => q i (Q.child W w Z i)) w (s.post (Q.pool Z) (Q.book W) w))

theorem turn_ok {M : Model J V} (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (l : List I) (q : I × ℕ → Finset V → Query J V)
    (g : I × ℕ → Finset V → Bare.Job V) (c : I × ℕ → Finset V → Count V)
    (growth : ∀ i X, Grows (g i X))
    (ok : ∀ i X, X ⊆ M.verts → Meets M (q i X) (g i X) (c i X))
    (sub : Z ⊆ M.verts) (s : Ledger V) (cap : Below (Bare.turn P order Q W Z l g s).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (turn P order Q W Z l q s) (Bare.turn P order Q W Z l g s)
      (Tally.mass M.verts (Tally.turn P Q W Z l g c) s) := by
  let w := Q.scheduled W Z l s P.L P.R
  let t := s.post (Q.pool Z) (Q.book W) w
  have batch := gather_ok (M := M) (q := fun i => q i (Q.child W w Z i))
    (g := fun i => g i (Q.child W w Z i)) (c := fun i => c i (Q.child W w Z i))
    (fun i => growth i _) (fun i => ok i _ ((filter_subset _ Z).trans sub)) w t cap
  exact batch.map (fun r => (Q.side W w Z (fun i => rep order (Q.child W w Z i) (r.1 i)),r.2))
end

/-! Use the existing local opponent position directly in the ticket. No inverse search is executed for new child queries. -/

section
variable {V J : Type} [DecidableEq V] (P : Plan V) (D : Page V)

abbrev Follow (J V : Type) := Ticket V → Finset V → Query J V

def choose (q : Follow J V) (U : Finset V) (f : Slot → V → ℕ) : Move J V := fun Z =>
  match D.T.select Z with
  | none => fun s => ret (fun _ => true,s)
  | some (j,x,c) =>
    let F := D.T.F j
    let A := D.A j
    let H := A.family F x c (rep D.T.order ((Blueprint.blank D).domain U j) (f j))
    turn P D.T.order (H.pivot F) ((A.bank F c).windows (A.values F c)) Z
      (List.finRange (opponents F c).length) (fun i => q (.window j c i.1.val i.2))

abbrev New (V X : Type) := ℕ → V → V → ℕ → Finset V → X

def FreshOk (M : Model J V) (q : Follow J V) (g : New V (Bare.Job V))
    (c : New V (Count V)) :=
  ∀ j a (i : Table.Index (D.T.F j) a × ℕ) X, X ⊆ M.verts →
    let v := (opponents (D.T.F j) a).get i.1
    Meets M (q (.window j a i.1.val i.2) X) (g j a v i.2 X) (c j a v i.2 X)

theorem choose_ok {M : Model J V} {q : Follow J V} {g : New V (Bare.Job V)}
    {c : New V (Count V)} (growth : ∀ j a v i X, Grows (g j a v i X))
    (ok : FreshOk D M q g c) (U : Finset V) (f : Slot → V → ℕ) :
    Plays M (choose P D q U f) (Bare.pick P D g U f) (Tally.pick P D g c U f) := by
  intro Z sub s cap
  unfold Bare.pick at cap
  unfold choose Bare.pick Tally.pick
  cases h : D.T.select Z with
  | none => exact returned _ _
  | some a =>
    rcases a with ⟨j,x,b⟩
    rw [h] at cap
    exact turn_ok P _ _ _ _ _ _ _ _ (fun i X => growth j b _ i.2 X) (ok j b) sub s cap
end

end Polylog.Fund.Replay
