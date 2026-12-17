import CorrelationClustering.AstraFastTree
import CorrelationClustering.AstraLayer

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*}

abbrev Query (V : Type*) := Col V → ℚ × ℕ
def values (read : Query V) : Col V → ℚ := fun c => (read c).1

/-- Use the parent's stored matrix for both orientations of a marginal. -/
def marginal (d : V → V → ℚ) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun a b => min (d a b) (d b a),fun _ _ => min_comm _ _⟩

/-- Charge a matrix lookup for each orientation, a minimum, a division,
and an addition per term, plus the final division. The two components
are accumulated together, so no child read is duplicated for accounting. -/
def queryStep (read : Query V) (d : V → V → ℚ) (F : Finset (Sym2 V)) (K : ℕ) :
    Query V := fun ⟨h,a,b,c,e⟩ =>
  let base := read (h,a,b,c,e)
  let extra : ℚ × ℕ := ∑ p ∈ F,
    let y := read (h ++ [p],a,b,c,e)
    (y.1 / marginal d p, y.2 + 5)
  ((base.1 + extra.1)/K, base.2 + extra.2 + 1)

theorem query_eq (read : Query V) (F : Finset (Sym2 V)) (K : ℕ) :
    values (queryStep read (distance (values read)) F K) = update (values read) F K := by
  funext c
  obtain ⟨h,a,b,x,y⟩ := c
  simp only [values,queryStep,update,Prod.fst_sum]
  rfl

theorem query_le (read : Query V) (d : V → V → ℚ) (F : Finset (Sym2 V)) (K n A : ℕ)
    (small : F.card ≤ n) (ha : 1 ≤ A) (cost : ∀ c, (read c).2 ≤ A) (c : Col V) :
    (queryStep read d F K c).2 ≤ (6*n+2)*A := by
  obtain ⟨h,a,b,x,y⟩ := c
  simp only [queryStep,Prod.snd_sum]
  have terms : ∑ p ∈ F, ((read (h ++ [p],a,b,x,y)).2 + 5) ≤ n * (A+5) := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => A+5)
      (fun p _ => Nat.add_le_add_right (cost _) 5))
    simpa using Nat.mul_le_mul_right (A+5) small
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add (cost _) terms) 1) (by nlinarith)

variable [DecidableEq V] {vs : List V}

theorem tree_size (w : Col V → ℚ) (qs : List V) : (tree w qs).card ≤ qs.toFinset.card := by
  have cap (ps : List (V × V)) (F : Finset (Sym2 V)) (rep : V → V)
      (mem : ∀ q ∈ ps, q.1 ∈ qs.toFinset ∧ q.2 ∈ qs.toFinset)
      (inv : KruskalInv qs.toFinset F rep) :
      (kruskal ps F rep).1.card ≤ qs.toFinset.card := by
    induction ps generalizing F rep with
    | nil =>
      rw [kruskal]
      exact le_trans (Nat.le_add_right _ _) inv.card.le
    | cons q ps ih =>
      have tail := fun p hp => mem p (List.mem_cons_of_mem q hp)
      obtain ⟨a,b⟩ := mem q List.mem_cons_self
      rw [kruskal]
      split
      · exact ih F rep tail inv
      · exact ih _ _ tail (inv.merge a b (by assumption))
  apply cap _ _ _ _ (kruskalInv_init _)
  rintro ⟨a,b⟩ h
  rw [pairs,(List.mergeSort_perm _ _).mem_iff] at h
  simpa using h

/-- One measured read for each entry of the stored distance matrix. -/
def readMatrix (xs : List V) (read : Query V) :=
  let tab := (xs.product xs).map fun p => (p,read ([],p.1,p.2,p.1,p.2))
  (fun a b => (fetch (0,0) (a,b) tab).1,(tab.map (fun x => x.2.2)).sum)

theorem readMatrix_eq (all : ∀ x, x ∈ vs) (read : Query V) :
    (readMatrix vs read).1 = distance (values read) := by
  funext a b
  exact congrArg Prod.fst (fetch_map (0,0) (fun p : V × V => read ([],p.1,p.2,p.1,p.2))
    (vs.product vs) (a,b) (by simp [all]))

theorem readMatrix_le (xs : List V) (read : Query V) (A : ℕ)
    (cost : ∀ c, (read c).2 ≤ A) : (readMatrix xs read).2 ≤ xs.length^2 * A := by
  have bound (ps : List (V × V)) :
      (ps.map (fun p => (read ([],p.1,p.2,p.1,p.2)).2)).sum ≤ ps.length * A := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_ * _)]
      exact Nat.add_le_add (cost _) ih
  have len : (xs.product xs).length = xs.length * xs.length := List.length_product xs xs
  simp only [readMatrix,List.map_map,Function.comp_def,sq,← len]
  exact bound _

#print axioms query_eq
#print axioms query_le
#print axioms tree_size
#print axioms readMatrix_eq
#print axioms readMatrix_le
end CorrelationClustering.Astra.Exec
