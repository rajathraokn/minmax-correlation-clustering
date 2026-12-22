import Polylog.Execute
import Polylog.Rounds

/-! Composition over the whole remaining set. A state may carry the
ledger and pending calls. Separated pairs require only one crossing
witness, in either orientation, regardless of the number of rounds. -/
namespace Polylog.Rounds
open Finset Windows
variable {V State : Type} [DecidableEq V]

/-- At each step finish the whole small remainder or use the checked
pivot outcome. Different rounds may have different query types. -/
inductive Choice (d : V → V → ℚ) (τ : ℚ) (C : V → V → Prop)
    (Z : Finset V) : (V → Bool) → Prop
  | finish (small : ∀ u ∈ Z, ∀ v ∈ Z, d u v < τ) :
      Choice d τ C Z (fun _ => true)
  | pivot {I : Type} {P : Pivot V} {W : Windows V I} {w : List (I × ℕ)}
      {f : I × ℕ → V → V} (dist : P.d = d) (mem : P.center ∈ Z)
      (res : P.Outcome W w Z f τ)
      (store : ∀ u ∈ Z, ∀ v ∈ Z, P.cause W w Z f u v → C u v) :
      Choice d τ C Z (P.side W w Z f)

variable {step : Step V State} {d : V → V → ℚ} {τ : ℚ} {C : V → V → Prop}
    {Inv : Finset V → State → Prop}

theorem partition (Z : Finset V) (s : State) (initial : Inv Z s)
    (stable : ∀ S state, Inv S state → S.Nonempty →
      Inv (rest S (step S state).1) (step S state).2)
    (rounds : ∀ S state, Inv S state → S.Nonempty →
      Choice d τ C S (step S state).1) :
    let out := run step Z.card Z s
    Inv ∅ out.2 ∧ Result d τ C Z out.1 := by
  refine run_spec ⟨?_,stable,?_,?_⟩ Z.card Z s le_rfl initial
  · intro S state ok ne
    generalize h : (step S state).1 = pick
    have ch := rounds S state ok ne
    rw [h] at ch
    cases ch with
    | finish => exact ⟨ne.choose,ne.choose_spec,rfl⟩
    | pivot _ mem res _ => exact ⟨_,mem,res.center⟩
  · intro S state ok u hu v hv
    have ch := rounds S state ok ⟨u,hu⟩
    generalize (step S state).1 = pick at *
    cases ch with
    | finish small => exact fun _ _ => small u hu v hv
    | pivot dist _ res _ => rw [← dist]; exact res.diameter u hu v hv
  · intro S state ok u hu v hv
    have ch := rounds S state ok ⟨u,hu⟩
    generalize (step S state).1 = pick at *
    cases ch with
    | finish => simp
    | pivot _ _ res store => exact fun yes no => store u hu v hv (res.crossing u hu v hv yes no)

end Polylog.Rounds
