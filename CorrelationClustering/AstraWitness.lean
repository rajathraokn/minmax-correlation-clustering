import CorrelationClustering.AstraBasis
import CorrelationClustering.AstraDenominator
import CorrelationClustering.AstraSize

namespace CorrelationClustering.Astra.LP
open Matrix
variable {V : Type*} [DecidableEq V]

/-- Combine repeated occurrences of a column, including opposite signs. -/
def entry (c : Col V) (ts : List (ℤ × Col V)) : ℤ :=
  (ts.map fun t => if c = t.2 then t.1 else 0).sum

theorem entry_bound (c : Col V) (ts : List (ℤ × Col V)) (N : ℕ)
    (le : ∀ t ∈ ts, t.1.natAbs ≤ N) : |entry c ts| ≤ (ts.length : ℤ) * N := by
  induction ts with
  | nil => simp [entry]
  | cons t ts ih =>
    have l : |t.1| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast le t List.mem_cons_self
    have e : |if c = t.2 then t.1 else 0| ≤ (N : ℤ) := by split <;> simp [l]
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (abs_add_le _ _).trans (add_le_add e (ih (fun u hu => le u (List.mem_cons_of_mem _ hu))))

theorem entry_dot (U : Finset (Col V)) (ts : List (ℤ × Col V))
    (scope : ∀ t ∈ ts, t.2 ∈ U) (x : Col V → ℝ) :
    ∑ j : U, (entry j.1 ts : ℝ) * x j.1 = (ts.map fun t => (t.1 : ℝ) * x t.2).sum := by
  induction ts with
  | nil => simp [entry]
  | cons t ts ih =>
    let j : U := ⟨t.2,scope t List.mem_cons_self⟩
    have step (i : U) : entry i.1 (t :: ts) =
        (if i = j then t.1 else 0) + entry i.1 ts := by
      simp only [entry,List.map_cons,List.sum_cons,Subtype.ext_iff,j]
    simp only [step,Int.cast_add,add_mul,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun u hu => scope u (List.mem_cons_of_mem _ hu))]
    simp [ite_mul,j]

def denBound (p m M : ℕ) := p.factorial * (m * M^2)^p

/-- Feasibility over the reals gives a common bounded rational grid
for all generated columns. This is a witness size bound, not a search. -/
theorem witness {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) (hb : B ≤ vs.length)
    (hit : ∃ w, Holds w (rows vs pos neg B r)) :
    let p := (columns vs r).toFinset.card
    let m := (rows vs pos neg B r).toFinset.card
    ∃ (D : ℕ) (w : Col V → ℚ), 0 < D ∧ D ≤ denBound p m ((vs.length+3)*(vs.length+1)) ∧
      Encoded w r D ∧ check w (rows vs pos neg B r) = true := by
  let U := (columns vs r).toFinset
  let P := (rows vs pos neg B r).toFinset
  let A : Matrix P U ℤ := Matrix.of fun i j => entry j.1 i.1.terms
  let b := fun i : P => i.1.bound
  let M := (vs.length+3)*(vs.length+1)
  let f := Int.castRingHom ℝ
  have bound (i : P) (j : U) : |A i j| ≤ M := by
    have h := rows_small all nd pos neg B r hb i.1 (List.mem_toFinset.mp i.2)
    apply le_trans (entry_bound j.1 i.1.terms (vs.length+1) (fun t ht => (h.2.2 t ht).1))
    exact_mod_cast Nat.mul_le_mul_right (vs.length+1) h.1
  have matrix_iff (w : Col V → ℝ) : Holds w (rows vs pos neg B r) ↔
      ∀ i, (A.map f *ᵥ (fun j : U => w j.1)) i ≤ b i := by
    have eq (i : P) : (A.map f *ᵥ (fun j : U => w j.1)) i =
        (i.1.terms.map fun t => (t.1 : ℝ) * w t.2).sum := by
      apply entry_dot U _ _ w
      exact fun t ht => List.mem_toFinset.mpr (rows_scope all nd pos neg B r hb
        i.1 (List.mem_toFinset.mp i.2) t ht)
    simp only [eq]
    exact ⟨fun h i => h i.1 (List.mem_toFinset.mp i.2),
      fun h row mem => h ⟨row,List.mem_toFinset.mpr mem⟩⟩
  let extend := fun x : U → ℝ => fun c => if h : c ∈ U then x ⟨c,h⟩ else 0
  have cube (x : U → ℝ) (feas : ∀ i, (A.map f *ᵥ x) i ≤ b i) (j : U) : 0 ≤ x j ∧ x j ≤ 1 := by
    have holds := (matrix_iff (extend x)).mpr (by simpa [extend] using feas)
    obtain ⟨J,eq,valid,up,_⟩ := (realizes_iff _ _ _ _ _).mp ((rows_iff _ all nd _ _ _ _).mp holds)
    obtain ⟨⟨h,a,c,d,e⟩,hj⟩ := j
    have len : h.length ≤ r := (columns_spec all _ _).mp (List.mem_toFinset.mp hj)
    have val := eq h len a c d e
    simp only [extend,dif_pos hj] at val
    rw [← val]
    exact ⟨(J h).nonneg _ _ _ _,valid.bounded up h len _ _ _ _⟩
  obtain ⟨z,hz⟩ := hit
  obtain ⟨D,a,hD,upper,le,feas⟩ := cube_witness A b M bound
    ⟨_,(matrix_iff z).mp hz⟩ cube
  let w : Col V → ℚ := fun c => if h : c ∈ U then a ⟨c,h⟩ / (D : ℚ) else 0
  refine ⟨D,w,hD,?_,?_,?_⟩
  · simpa only [Fintype.card_coe,denBound,U,P,M] using upper
  · intro c len
    have mem : c ∈ U := List.mem_toFinset.mpr ((columns_spec all _ _).mpr len)
    exact ⟨a ⟨c,mem⟩,le _,dif_pos mem⟩
  · rw [check_iff,matrix_iff]
    simpa [w] using feas

theorem den_bits (p m M : ℕ) : denBound p m M ≤ 2^(p*(p+m+2*M)) := by
  calc
    _ ≤ p^p * (m*M^2)^p := Nat.mul_le_mul_right _ (Nat.factorial_le_pow p)
    _ = (p*(m*M^2))^p := (mul_pow _ _ _).symm
    _ ≤ ((2^p)*(2^m*(2^M)^2))^p := by
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(p*(p+m+2*M)) := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_mul]; congr 1; ring

/-- An explicit polynomial bound on the exponent of two in terms of
the input size and conditioning depth. -/
def bitBound (n r : ℕ) :=
  let p := (n^2+1)^r * n^4
  let m := n*(n+2) + (n^2+1)^r * (n^4*(n+8))
  p*(p+m+2*((n+3)*(n+1)))

theorem witness_bits {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) (hb : B ≤ vs.length) :
    (∃ w, Holds w (rows vs pos neg B r)) ↔
    ∃ (D : ℕ) (w : Col V → ℚ), 0 < D ∧ D ≤ 2^bitBound vs.length r ∧
      Encoded w r D ∧ check w (rows vs pos neg B r) = true := by
  constructor
  · intro hit
    obtain ⟨D,w,hd,bound,grid,pass⟩ := witness all nd pos neg B r hb hit
    refine ⟨D,w,hd,(bound.trans (den_bits _ _ _)).trans ?_,grid,pass⟩
    have cols := (List.toFinset_card_le _).trans (columns_bound vs r)
    have rs := (List.toFinset_card_le _).trans (rows_bound vs pos neg B r)
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul cols (Nat.add_le_add_right (Nat.add_le_add cols rs) _))
  · rintro ⟨_,w,_,_,_,pass⟩
    exact ⟨_,(check_iff w _).mp pass⟩

#print axioms witness
#print axioms witness_bits
end CorrelationClustering.Astra.LP
