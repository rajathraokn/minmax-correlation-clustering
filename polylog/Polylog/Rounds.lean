import Polylog.Base

/-! Each step peels one nonempty final part. A terminal step can peel
the whole remainder. The state can include the global credit ledger.
Each step is evaluated once for all output labels. -/
namespace Polylog.Rounds
open Finset
variable {V State : Type}
abbrev Step (V State : Type) := Finset V → State → (V → Bool) × State

def rest (S : Finset V) (side : V → Bool) := S.filter fun x => side x = false

def run (step : Step V State) : ℕ → Finset V → State → (V → ℕ) × State
  | 0, _, s => (fun _ => 0,s)
  | fuel+1, S, s =>
    if S.card = 0 then (fun _ => 0,s)
    else
      let p := step S s
      let r := run step fuel (rest S p.1) p.2
      (fun v => if p.1 v then 0 else (r.1 v)+1,r.2)

variable {step : Step V State} {d : V → V → ℚ} {τ : ℚ} {C : V → V → Prop}
    {Inv : Finset V → State → Prop}

structure Good (step : Step V State) (d : V → V → ℚ) (τ : ℚ) (C : V → V → Prop)
    (Inv : Finset V → State → Prop) : Prop where
  progress : ∀ S s, Inv S s → S.Nonempty → ∃ x ∈ S, (step S s).1 x = true
  stable : ∀ S s, Inv S s → S.Nonempty → Inv (rest S (step S s).1) (step S s).2
  small : ∀ S s, Inv S s → ∀ u ∈ S, ∀ v ∈ S,
    (step S s).1 u = true → (step S s).1 v = true → d u v < τ
  crossing : ∀ S s, Inv S s → ∀ u ∈ S, ∀ v ∈ S,
    (step S s).1 u = true → (step S s).1 v = false → C u v

def Result (d : V → V → ℚ) (τ : ℚ) (C : V → V → Prop) (S : Finset V) (f : V → ℕ) :=
  ∀ u ∈ S, ∀ v ∈ S, (f u = f v → d u v < τ) ∧ (f u ≠ f v → C u v ∨ C v u)

theorem run_spec (h : Good step d τ C Inv) (fuel : ℕ) (S : Finset V) (s : State)
    (size : S.card ≤ fuel) (ok : Inv S s) :
    Inv ∅ (run step fuel S s).2 ∧ Result d τ C S (run step fuel S s).1 := by
  induction fuel generalizing S s with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst S
    exact ⟨ok,by simp [Result]⟩
  | succ k ih =>
    by_cases empty : S.card = 0
    · have e := card_eq_zero.mp empty
      subst S
      simpa [run,Result] using ok
    have ne := card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨a,ha,yes⟩ := h.progress _ _ ok ne
    let T := rest S (step S s).1
    have lt : T.card < S.card := card_lt_card
      (filter_ssubset.mpr ⟨a,ha,by simp [yes]⟩)
    obtain ⟨stay,res⟩ := ih T (step S s).2 (by omega) (h.stable _ _ ok ne)
    rw [run,ite_eq_right empty]
    refine ⟨stay,fun u hu v hv => ?_⟩
    dsimp only
    cases b : (step S s).1 u <;> cases c : (step S s).1 v
    · simpa only [Bool.false_eq_true,ite_false,ne_eq,Nat.add_right_cancel_iff] using
        res u (mem_filter.mpr ⟨hu,b⟩) v (mem_filter.mpr ⟨hv,c⟩)
    · exact ⟨fun e => by simp at e,fun _ => Or.inr (h.crossing S s ok v hv u hu c b)⟩
    · exact ⟨fun e => by simp at e,fun _ => Or.inl (h.crossing S s ok u hu v hv b c)⟩
    · exact ⟨fun _ => h.small S s ok u hu v hv b c,fun ne => (ne rfl).elim⟩

end Polylog.Rounds

