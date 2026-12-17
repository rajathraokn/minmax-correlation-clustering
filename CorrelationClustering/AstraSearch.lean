import CorrelationClustering.AstraSize

namespace CorrelationClustering.Astra.LP
variable {V : Type*}

abbrev Solver (V : Type*) := List (Row V) → Col V → ℚ

/-- Only completeness is required. Every candidate is checked independently. -/
def Complete (solver : Solver V) : Prop :=
  ∀ input, (∃ w, check w input = true) → check (solver input) input = true

/-- Return the first accepted candidate, including the zero budget. -/
def scan (test : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if test 0 then some 0 else none
  | k+1 =>
    match scan test k with
    | some b => some b
    | none => if test (k+1) then some (k+1) else none

theorem scan_spec (test : ℕ → Bool) (k : ℕ) :
    (scan test k = none ∧ ∀ b ≤ k, test b = false) ∨
    ∃ b ≤ k, scan test k = some b ∧ test b = true ∧ ∀ a ≤ k, test a = true → b ≤ a := by
  induction k with
  | zero => cases h : test 0 <;> simp [scan,h]
  | succ k ih =>
    rw [scan]
    rcases ih with ⟨e,fail⟩ | ⟨b,hb,e,good,first⟩
    · rw [e]
      by_cases last : test (k+1) = true
      · refine Or.inr ⟨k+1,le_rfl,by simp [last],last,?_⟩
        intro a _ yes
        exact Nat.lt_of_not_ge (fun ha => by simp [fail a ha] at yes)
      · refine Or.inl ⟨by simp [last],?_⟩
        intro a ha
        rcases Nat.eq_or_lt_of_le ha with rfl | lt
        · exact Bool.eq_false_iff.mpr last
        · exact fail a (Nat.le_of_lt_succ lt)
    · rw [e]
      refine Or.inr ⟨b,by omega,rfl,good,?_⟩
      intro a ha yes
      rcases Nat.eq_or_lt_of_le ha with rfl | lt
      · omega
      exact first a (Nat.le_of_lt_succ lt) yes

variable [DecidableEq V]

def accepted (solver : Solver V) (vs : List V) (pos neg : V → Finset V) (r B : ℕ) :=
  let input := rows vs pos neg B r
  check (solver input) input

def search (solver : Solver V) (vs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  scan (accepted solver vs pos neg r) vs.length

/-- For any solver that succeeds on rationally feasible inputs, the checked
search finds the smallest rationally feasible budget up to the cap. -/
theorem search_spec {solver : Solver V} (complete : Complete solver) (vs : List V)
    (pos neg : V → Finset V) (r : ℕ)
    (hit : ∃ b ≤ vs.length, ∃ w, check w (rows vs pos neg b r) = true) :
    ∃ b ≤ vs.length, search solver vs pos neg r = some b ∧
      accepted solver vs pos neg r b = true ∧
      ∀ a ≤ vs.length, ∀ w, check w (rows vs pos neg a r) = true → b ≤ a := by
  rcases scan_spec (accepted solver vs pos neg r) vs.length with
    ⟨_,bad⟩ | ⟨b,hb,e,ok,first⟩
  · obtain ⟨a,ha,w,h⟩ := hit
    have yes : accepted solver vs pos neg r a = true := complete _ ⟨w,h⟩
    simp [bad a ha] at yes
  exact ⟨b,hb,e,ok,fun a ha w h => first a ha (complete _ ⟨w,h⟩)⟩

#print axioms search_spec
end CorrelationClustering.Astra.LP
