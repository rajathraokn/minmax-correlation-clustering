import Polylog.Book

namespace Polylog.Fund
open Finset Shared
variable {V : Type} [DecidableEq V]

/-- At the end of one round the score already covers all crossings,
and the unpeeled points still have one unused payment each. -/
structure Round (P : Plan V) (a b : V → ℕ) (Z : Finset V) (d : Matrix V) (τ : ℚ)
    (s : State V) (out : (V → Bool) × State V) : Prop where
  progress : ∃ v ∈ Z, out.1 v = true
  stay : Good P out.2 (a + reserve (Rounds.rest Z out.1) 1) b
  inc : s.score ≤ out.2.score
  small : ∀ u ∈ Z, ∀ v ∈ Z, out.1 u = true → out.1 v = true → d u v < τ
  crossing : ∀ u ∈ Z, ∀ v ∈ Z, out.1 u = true → out.1 v = false → Paid P out.2 u v

variable {P : Plan V} {s : State V} {a b : V → ℕ} {Z U : Finset V}
    {d : Matrix V} {τ : ℚ}

theorem close (ne : Z.Nonempty) (h : Good P s (a + reserve Z 1) b)
    (small : ∀ u ∈ Z, ∀ v ∈ Z, d u v < τ) :
    Round P a b Z d τ s (fun _ => true,s) := by
  refine ⟨⟨ne.choose,ne.choose_spec,rfl⟩,h.weaken ?_ le_rfl,le_rfl,
    fun _ hu _ hv _ _ => small _ hu _ hv,by simp⟩
  intro u
  simp [Rounds.rest,reserve]

def loop (step : Rounds.Step V (State V)) (U : Finset V) : Task V :=
  Rounds.run step U.card U

theorem loop_spec {step : Rounds.Step V (State V)}
    (h : Good P s (a + reserve U 1) b)
    (rounds : ∀ Z, Z ⊆ U → Z.Nonempty → ∀ t : State V, s.score ≤ t.score →
      Good P t (a + reserve Z 1) b → Round P a b Z d τ t (step Z t)) :
    let out := loop step U s
    Good P out.2 a b ∧ s.score ≤ out.2.score ∧ Partition P out.2 U d τ out.1 := by
  suffices ∀ k Z (t : State V), Z ⊆ U → Z.card ≤ k → s.score ≤ t.score →
      Good P t (a + reserve Z 1) b →
      let out := Rounds.run step k Z t
      Good P out.2 a b ∧ t.score ≤ out.2.score ∧ Partition P out.2 Z d τ out.1 from
    this U.card U s Subset.rfl le_rfl le_rfl h
  have empty (t : State V) (ok : Good P t (a + reserve ∅ 1) b) : Good P t a b :=
    ok.weaken (fun _ => Nat.le_add_right _ _) le_rfl
  intro k
  induction k with
  | zero =>
    intro Z t _ size _ ok
    have e : Z = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst Z
    exact ⟨empty _ ok,le_rfl,by simp [Partition]⟩
  | succ k ih =>
    intro Z t sub size le ok
    by_cases zero : Z.card = 0
    · have e := card_eq_zero.mp zero
      subst Z
      simp [Rounds.run,Partition,empty _ ok]
    have r := rounds Z sub (card_pos.mp (Nat.pos_of_ne_zero zero)) t le ok
    obtain ⟨x,hx,yes⟩ := r.progress
    let T := Rounds.rest Z (step Z t).1
    have lt : T.card < Z.card := card_lt_card
      (filter_ssubset.mpr ⟨x,hx,by simp [yes]⟩)
    obtain ⟨stay,inc,res⟩ := ih T (step Z t).2 ((filter_subset ..).trans sub)
      (by omega) (le.trans r.inc) r.stay
    rw [Rounds.run,ite_eq_right zero]
    refine ⟨stay,r.inc.trans inc,fun u hu v hv => ?_⟩
    dsimp only
    cases p : (step Z t).1 u <;> cases q : (step Z t).1 v
    · simpa only [Bool.false_eq_true,ite_false,ne_eq,Nat.add_right_cancel_iff] using
        res u (mem_filter.mpr ⟨hu,p⟩) v (mem_filter.mpr ⟨hv,q⟩)
    · exact ⟨fun e => by simp at e,fun _ => (r.crossing v hv u hu q p).swap.grow inc⟩
    · exact ⟨fun e => by simp at e,fun _ => (r.crossing u hu v hv p q).grow inc⟩
    · exact ⟨fun _ => r.small u hu v hv p q,fun ne => (ne rfl).elim⟩

end Polylog.Fund
