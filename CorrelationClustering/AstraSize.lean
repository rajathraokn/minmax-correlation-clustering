import CorrelationClustering.AstraForm
import Mathlib.Tactic.Ring

namespace CorrelationClustering.Astra.LP
variable {V : Type*}

private theorem flat_bound {α β : Type*} (xs : List α) (f : α → List β) (m : ℕ)
    (bound : ∀ a, (f a).length ≤ m) : (xs.flatMap f).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (bound a)

theorem words_bound (vs : List V) (r : ℕ) : (words vs r).length ≤ (vs.length^2+1)^r := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    rw [words,List.length_cons,pow_succ,mul_add,mul_one]
    rw [mul_comm _ (vs.length^2),sq vs.length,mul_assoc]
    apply Nat.add_le_add _ (Nat.one_le_pow _ _ (by omega))
    apply flat_bound
    intro x
    apply flat_bound
    intro y
    simpa only [List.length_map,sq vs.length] using ih

theorem columns_bound (vs : List V) (r : ℕ) :
    (columns vs r).length ≤ (vs.length^2+1)^r * vs.length^4 := by
  apply le_trans _ (Nat.mul_le_mul_right _ (words_bound vs r))
  unfold columns
  apply flat_bound
  intro h
  rw [show vs.length^4 = vs.length*(vs.length*(vs.length*vs.length)) by ring]
  apply flat_bound
  intro a
  apply flat_bound
  intro b
  apply flat_bound
  intro c
  simp

private theorem quad_bound (vs : List V) (f : V → V → V → V → List (Row V)) (m : ℕ)
    (le : ∀ x y z u, (f x y z u).length ≤ m) : (quad vs f).length ≤ vs.length^4*m := by
  rw [show vs.length^4*m = vs.length*(vs.length*(vs.length*(vs.length*m))) by ring]
  exact flat_bound _ _ _ fun a => flat_bound _ _ _ fun b =>
    flat_bound _ _ _ fun c => flat_bound _ _ _ (le a b c)

variable [DecidableEq V]

theorem rows_bound (vs : List V) (pos neg : V → Finset V) (B r : ℕ) :
    (rows vs pos neg B r).length ≤
      vs.length * (vs.length+2) + (vs.length^2+1)^r * (vs.length^4 * (vs.length+8)) := by
  rw [rows,List.length_append]
  apply Nat.add_le_add (flat_bound _ _ _ (by intro; simp [top]))
  apply le_trans _ (Nat.mul_le_mul_right _ (words_bound vs r))
  apply flat_bound
  intro h
  rw [List.length_append,show vs.length+8 = (vs.length+5)+3 by omega,mul_add]
  apply Nat.add_le_add (quad_bound _ _ _ (by intros; simp [geometry]))
  split
  · exact quad_bound _ _ _ (by intros; simp [advance])
  · simp

/-- All integer data are bounded by n+1 in magnitude. Column labels refer
only to histories in the enumeration. A row has at most n+3 stored terms. -/
def Small (n r : ℕ) (rs : List (Row V)) : Prop :=
  ∀ row ∈ rs, row.terms.length ≤ n+3 ∧ row.bound.natAbs ≤ n+1 ∧
    ∀ t ∈ row.terms, t.1.natAbs ≤ n+1 ∧ t.2.1.length ≤ r

omit [DecidableEq V] in
theorem small_quad (vs : List V) (f : V → V → V → V → List (Row V)) (n r : ℕ)
    (p : ∀ a b c d, Small n r (f a b c d)) : Small n r (quad vs f) := by
  intro row hr
  simp only [quad,List.mem_flatMap] at hr
  obtain ⟨a,_,b,_,c,_,d,_,e⟩ := hr
  exact p a b c d row e

theorem rows_small {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) (hb : B ≤ vs.length) :
    Small vs.length r (rows vs pos neg B r) := by
  have count (N : Finset V) : N.card ≤ vs.length := by
    rw [← List.toFinset_card_of_nodup nd]
    exact Finset.card_le_card fun x _ => List.mem_toFinset.mpr (all x)
  have short (N : Finset V) : (neighbors vs N).length ≤ vs.length :=
    List.length_filter_le _ _
  intro row hr
  rw [rows,List.mem_append] at hr
  rcases hr with a | b
  · obtain ⟨x,_,e⟩ := List.mem_flatMap.mp a
    simp only [top,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at e
    rcases e with (rfl | rfl) | ⟨y,_,rfl⟩
    · have l := short (pos x)
      simp [-Prod.forall]; omega
    · have h := count (neg x)
      have l := short (neg x)
      simp [-Prod.forall]; omega
    · simp
  obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp b
  have len := (words_spec all r h).mp hh
  rcases List.mem_append.mp mem with g | a
  · apply small_quad vs (geometry vs h) vs.length r _ row g
    intro x y z u
    simp [Small,geometry,len,-Prod.forall]
  · split at a
    next lt =>
      apply small_quad vs (advance vs pos B h) vs.length r _ row a
      intro x y z u
      have l := short (pos z)
      simp [Small,advance,len,-Prod.forall,show h.length+1 ≤ r from lt]
      omega
    next => contradiction

theorem rows_scope {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) (hb : B ≤ vs.length) :
    ∀ row ∈ rows vs pos neg B r, ∀ t ∈ row.terms, t.2 ∈ columns vs r := by
  intro row hr t ht
  exact (columns_spec all r t.2).mpr ((rows_small all nd pos neg B r hb row hr).2.2 t ht).2

#print axioms rows_scope
#print axioms columns_bound
#print axioms rows_bound
#print axioms rows_small
end CorrelationClustering.Astra.LP
