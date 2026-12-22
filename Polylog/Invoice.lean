import Polylog.Fund

namespace Polylog.Fund
open Finset Shared
variable {V I : Type} [DecidableEq V] {P : Plan V} {s : State V} {a b : V → ℕ}
    {U Y : Finset V} {x : Matrix V} {u v : V}

def restrict (U : Finset V) (x : Matrix V) (u v : V) :=
  if u ∈ U ∧ v ∈ U then x u v else 0

def invoice (U : Finset V) (d : Matrix V) (S : Finset I) (t : I → Matrix V) (u v : V) :=
  restrict U d u v + ∑ i ∈ S, restrict U (t i) u v

def add (s : State V) (x : Matrix V) : State V :=
  ⟨s.book,fun u v => s.score u v + x u v⟩

theorem row (d : Basic P.G P.B Y 1 x) (sub : U ⊆ Y) (verts : U ⊆ P.G.verts) (hu : u ∈ U) :
    P.weight (restrict U x) u ≤ P.B := by
  have eq : P.weight (restrict U x) u = ∑ v ∈ U, P.G.pos u v * x u v := by
    unfold Plan.weight
    rw [← sum_subset verts (f := fun v => P.G.pos u v * restrict U x u v)
      (by intro v _ hv; simp [restrict,hv])]
    exact sum_congr rfl fun v hv => by simp [restrict,hu,hv]
  rw [eq]
  have pay := d.2.2.2.2.2 u (sub hu)
  rw [one_mul] at pay
  exact (sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
    mul_nonneg (P.G.pos_nn u v) (d.2.1 u v).1).trans pay

structure Bill (P : Plan V) (U : Finset V) (x : Matrix V) : Prop where
  nn : ∀ u v, 0 ≤ x u v
  bound : ∀ u ∈ P.G.verts, P.weight x u ≤ reserve U 1 u * P.unitCost

theorem Bill.insert (q : Bill P U x) (h : Good P s a (b + reserve U 1)) :
    Good P (add s x) a b ∧ s.score ≤ (add s x).score ∧ x ≤ (add s x).score := by
  refine ⟨⟨h.bank,fun i j => add_nonneg (h.nn i j) (q.nn i j),h.pays,?_⟩,
    fun i j => le_add_of_nonneg_right (q.nn i j),fun i j => le_add_of_nonneg_left (h.nn i j)⟩
  intro i hi
  have old := h.bills i hi
  simp only [Pi.add_apply,Nat.cast_add] at old
  simp only [add,Plan.plus]
  linarith only [old,q.bound i hi]

end Polylog.Fund
