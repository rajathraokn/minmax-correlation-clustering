import Polylog.Fund

namespace Polylog.Fund
open Finset Shared
variable {V : Type}

/-- The output statement has no ranking or history witnesses. -/
def Partition (P : Plan V) (s : State V) (U : Finset V) (d : Matrix V) (τ : ℚ)
    (f : V → ℕ) :=
  ∀ u ∈ U, ∀ v ∈ U, (f u = f v → d u v < τ) ∧ (f u ≠ f v → Paid P s u v)

abbrev Task (V : Type) := State V → (V → ℕ) × State V

def Contract (P : Plan V) (run : Task V) (need : V → ℕ) (U : Finset V)
    (d : Matrix V) (τ : ℚ) :=
  ∀ (s : State V) (a b : V → ℕ), Good P s (a + need) (b + need) →
    let out := run s
    Good P out.2 a b ∧ s.score ≤ out.2.score ∧ Partition P out.2 U d τ out.1

variable {P : Plan V} {s t : State V} {U : Finset V} {d : Matrix V} {τ : ℚ} {f : V → ℕ}

theorem Partition.grow (p : Partition P s U d τ f) (le : s.score ≤ t.score) :
    Partition P t U d τ f := by
  intro u hu v hv
  obtain ⟨eq,ne⟩ := p u hu v hv
  exact ⟨eq,fun h => (ne h).grow le⟩

def done : Task V := fun x => (fun _ => 0,x)

theorem finish {need : V → ℕ} (small : ∀ u ∈ U, ∀ v ∈ U, d u v < τ) :
    Contract P done need U d τ := by
  intro s a b h
  exact ⟨h.weaken (fun i => Nat.le_add_right _ _) (fun i => Nat.le_add_right _ _),
    le_rfl,fun _ hu _ hv => ⟨fun _ => small _ hu _ hv, fun e => (e rfl).elim⟩⟩

section Representatives
variable [DecidableEq V]
def first (U : Finset V) (f : V → ℕ) (i : ℕ) : List V → Option V
  | [] => none
  | v :: l => if v ∈ U ∧ f v = i then some v else first U f i l

def rep (order : List V) (U : Finset V) (f : V → ℕ) (v : V) :=
  (first U f (f v) order).getD v

theorem first_spec {v : V} {order : List V} (hv : v ∈ U) (mem : v ∈ order) :
    ∃ x ∈ U, f x = f v ∧ first U f (f v) order = some x := by
  induction order with
  | nil => simp at mem
  | cons u l ih =>
    rw [first]
    split
    next h => exact ⟨u,h.1,h.2,rfl⟩
    next h =>
      rcases List.mem_cons.mp mem with rfl|a
      · exact (h ⟨hv,rfl⟩).elim
      · exact ih a

theorem Partition.representatives {order : List V} (p : Partition P s U d τ f)
    (all : ∀ u ∈ U, u ∈ order) :
    let r := rep order U f
    (∀ u ∈ U, r u ∈ U ∧ d u (r u) < τ) ∧
    ∀ u ∈ U, ∀ v ∈ U, r u ≠ r v → Paid P s u v := by
  constructor
  · intro u hu
    obtain ⟨x,hx,e,h⟩ := first_spec (f := f) hu (all _ hu)
    simp only [rep,h,Option.getD_some]
    exact ⟨hx,(p u hu x hx).1 e.symm⟩
  · intro u hu v hv ne
    apply (p _ hu _ hv).2
    intro eq
    obtain ⟨x,_,_,h⟩ := first_spec (f := f) hu (all _ hu)
    exact ne (by simp [rep,← eq,h])

end Representatives
end Polylog.Fund
