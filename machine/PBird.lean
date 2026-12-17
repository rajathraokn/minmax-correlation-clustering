/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
-- Spec extracted and adapted for Lean 4.20.1
import PCramer
namespace BirdDet

variable {n p : ℕ}

lemma bird_cycle {α : Type*} (x : Fin (n+1) → α) (p : Fin (n+1)) :
    Fin.cons (x p) (p.removeNth x) = x ∘ p.cycleRange.symm := by
  funext i
  cases i using Fin.cases <;> simp [Fin.removeNth]

lemma bird_tail {α : Type*} (i : α) (f : Fin n → α) :
    Fin.cons i f ∘ Fin.succ = f := by funext j; simp

lemma bird_skip {α : Type*} (i : α) (f : Fin (n+1) → α) (s : Fin (n+1)) :
    Fin.cons i f ∘ s.succ.succAbove = Fin.cons i (s.removeNth f) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.removeNth, Fin.succ_succAbove_zero]

lemma bird_id : Fin.cons 0 Fin.succ = (id : Fin (n+1) → Fin (n+1)) := by
  funext j
  cases j using Fin.cases <;> simp

lemma bird_cons {f : Fin p → Fin n} {a : Fin n} :
    StrictMono (Fin.cons a f) ↔ (∀ j, a < f j) ∧ StrictMono f := by
  constructor
  · intro h
    exact ⟨fun j => by simpa using h (Fin.succ_pos j),
      fun i j hij => by simpa using h (Fin.succ_lt_succ_iff.mpr hij)⟩
  · rintro ⟨ha,hf⟩ i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all
    exact hf h

lemma bird_full {f : Fin p → Fin (p+1)} :
    StrictMono (Fin.cons 0 f) ↔ f = Fin.succ := by
  refine ⟨fun h => ?_, fun h => by rw [h,bird_id]; exact strictMono_id⟩
  have he : Fin.cons 0 f = id := (h.range_inj strictMono_id).mp
    ((Set.range_eq_univ.mpr (Finite.surjective_of_injective h.injective)).trans Set.range_id.symm)
  funext i
  simpa using congrFun he i.succ

lemma bird_range (f : Fin (p+1) → Fin n) (k : Fin (p+1)) :
    Set.range f = insert (f k) (Set.range (k.removeNth f)) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases h : j = k
    · exact Or.inl (congrArg f h)
    obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨q,rfl⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨k,rfl⟩
    · exact ⟨k.succAbove j,rfl⟩

end BirdDet

namespace BirdDet

open Function
variable {R : Type*} [CommRing R] {m n : ℕ}
namespace Spec

open scoped BigOperators

/-- One entry of one Matrix/Fin Bird recurrence step. -/
def stepEntry {n : ℕ} (A F : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  .of fun i j ↦ (-∑ k ∈ Finset.Ioi i, F k k) * A i j +
    ∑ k ∈ Finset.Ioi i, F i k * A k j

/-- A version of the Bird determinant algorithm that is stated in terms of `Matrix`. -/
def birdDet {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : R :=
  match n with
  | 0 => 1
  | k + 1 => (-1 : R) ^ k * (stepEntry A)^[k] A 0 0

theorem stepEntry_eq {n : ℕ} (A F : Matrix (Fin n) (Fin n) R) :
    stepEntry A F =
      .of fun i j ↦ (-∑ k ∈ Finset.Ioi i, F k k) * A i j
        + ∑ k ∈ Finset.Ioi i, F i k * A k j := by
  rfl

@[simp]
theorem birdDetSpec_zero (A : Matrix (Fin 0) (Fin 0) R) :
    birdDet A = 1 := by
  rfl

theorem birdDetSpec_succ {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    birdDet A = (-1 : R) ^ k * (stepEntry A)^[k] A 0 0 := by
  rw [birdDet]

end Spec

variable (A : Matrix (Fin n) (Fin n) R) {p : ℕ}

/-- Bird's bordered minor `f[iα, jα]`. -/
abbrev bminor (i j : Fin n) (α : Fin p → Fin n) : R :=
  (A.submatrix (Fin.cons i α) (Fin.cons j α)).det

/-- Bird's principal minor `f[α, α]`. -/
abbrev pminor (α : Fin p → Fin n) : R :=
  (A.submatrix α α).det

lemma det_submatrix_removeNth_eq_sign_mul_bminor
  (α : Fin (p + 1) → Fin n) (i : Fin n) (s : Fin (p + 1)) :
    (A.submatrix (Fin.cons i (s.removeNth α)) α).det =
      (-1 : R) ^ s.val * bminor A i (α s) (s.removeNth α) :=
  calc
    _ = (-1 : R) ^ s.val * ((A.submatrix (Fin.cons i (s.removeNth α)) α)
        |>.submatrix id (Fin.cycleRange s).symm).det := by
      rw [Matrix.det_permute']
      simp [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ s.val * bminor A i (α s) (s.removeNth α) := by
      congrm _ * Matrix.det ?_
      simp [bird_cycle]

/-- First-column Laplace expansion of a bordered minor -/
theorem det_bordered_expand (α : Fin (p + 1) → Fin n) (i j : Fin n) :
    bminor A i j α =
      pminor A α * A i j - ∑ s : Fin (p + 1), bminor A i (α s) (s.removeNth α) * A (α s) j := calc
  _ = A i j * pminor A α +
        ∑ s : Fin (p + 1), (-1 : R) ^ (s.val + 1) * A (α s) j *
          (A.submatrix (Fin.cons i (s.removeNth α)) α).det := by
      rw [bminor, Matrix.det_succ_column_zero, Fin.sum_univ_succ]; simp [bird_tail,bird_skip]
  _ = pminor A α * A i j +
        ∑ s : Fin (p + 1),
          ((-1 : R) ^ (s.val + 1) *
            (A.submatrix (Fin.cons i (s.removeNth α)) α).det) * A (α s) j := by
    simp only [mul_comm (A i j), mul_right_comm]
  _ = pminor A α * A i j +
      ∑ s : Fin (p + 1), -(bminor A i (α s) (s.removeNth α) * A (α s) j) := by
    simp only [det_submatrix_removeNth_eq_sign_mul_bminor, ← mul_assoc, ← pow_add]; aesop
  _ = pminor A α * A i j -
      ∑ s : Fin (p + 1), bminor A i (α s) (s.removeNth α) * A (α s) j := by
    simp only [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A bordered minor is zero when its border column already occurs in the word. -/
theorem bminor_eq_zero_of_mem_range
    {k : Fin n} (α : Fin p → Fin n) (i : Fin n) (hk : k ∈ Set.range α) :
    bminor A i k α = 0 := by
  obtain ⟨q, rfl⟩ := hk
  -- The repeated columns in the submatrix used in bminor are `0` and `q + 1`.
  exact Matrix.det_zero_of_column_eq q.succ_ne_zero <| by simp

/-- `S p i` is Bird's `Sₚ(βᵢ)`: words `α` of length `p` over the alphabet `βᵢ`. -/
def S (p : ℕ) (i : Fin n) : Finset (Fin p → Fin n) :=
  {α : Fin p → Fin n | StrictMono (Fin.cons i α)}

/-- Membership in `S p i` is strict monotonicity of the bordered word. -/
theorem mem_S_iff {p : ℕ} {i : Fin n} {α : Fin p → Fin n} :
    α ∈ S p i ↔ StrictMono (Fin.cons i α) :=
  by simp [S]

/-- The base case of equation (1): `S₀(α) = {ε}`, the singleton of the empty
word `ε`. -/
theorem S_zero (i : Fin n) : S 0 i = {![]} := by
  ext; simp [mem_S_iff, Fin.strictMono_iff_lt_succ, eq_iff_true_of_subsingleton]

/-- The unique maximum-length word over the symbols above `0` is `Fin.succ`. -/
@[simp]
lemma S_zero_eq_singleton {p : ℕ} : S p 0 = {Fin.succ} := by
  ext; simp [mem_S_iff,bird_full]

/-! ## Decomposition `S_{p+1}(βᵢ) = { kα | k ∈ βᵢ, α ∈ S_p(β_k) }` -/

/-- `S (p + 1) i` can be written as the image of a `biUnion` -/
theorem S_succ_eq_biUnion {p : ℕ} (i : Fin n) :
    S (p + 1) i = (Finset.Ioi i).biUnion fun k ↦ (S p k).image (Fin.cons k) := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioi, mem_S_iff]
  refine ⟨fun hα ↦ ⟨α 0, (bird_cons.mp hα).1 0, Fin.tail α, ?_, Fin.cons_self_tail α⟩, ?_⟩
  · simp only [Fin.cons_self_tail]
    exact hα.comp Fin.strictMono_succ
  · rintro ⟨k, hk, u, hu, rfl⟩
    exact StrictMono.vecCons hu hk

/-- A symbol above `i` that does not occur in a word in `S p i` can be inserted while
preserving strict monotonicity. -/
lemma exists_insertNth_mem_S {p : ℕ} {i : Fin n} {α : Fin p → Fin n} {k : Fin n}
    (hα : α ∈ S p i) (hik : i < k) (hk : k ∉ Set.range α) :
    ∃ t : Fin (p + 1), t.insertNth k α ∈ S (p + 1) i := by
  obtain ⟨ha, hm⟩ := bird_cons.mp (mem_S_iff.mp hα)
  let s := insert k (Finset.univ.image α)
  have hc : s.card = p+1 := by
    rw [show s = _ from rfl, Finset.card_insert_of_notMem,Finset.card_image_of_injective _ hm.injective]
    · simp
    · simpa [Set.mem_range] using hk
  let β := s.orderEmbOfFin hc
  have hr : Set.range β = insert k (Set.range α) := by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  obtain ⟨t,ht⟩ := show k ∈ Set.range β from hr.symm ▸ Set.mem_insert _ _
  have he : t.removeNth β = α := by
    apply ((β.strictMono.comp (Fin.strictMono_succAbove t)).range_inj hm).mp
    change Set.range (t.removeNth β) = Set.range α
    rw [bird_range β t,ht] at hr
    ext x
    by_cases h : x = k
    · subst x
      have hh : k ∉ Set.range (t.removeNth β) := by
        rintro ⟨q,hq⟩
        exact Fin.succAbove_ne t q (β.injective (hq.trans ht.symm))
      simp [hh,hk]
    · simpa [h] using Set.ext_iff.mp hr x
  use t
  rw [← he,← ht,Fin.insertNth_self_removeNth,mem_S_iff,bird_cons]
  refine ⟨fun j => ?_,β.strictMono⟩
  have hj : β j ∈ insert k (Set.range α) := hr ▸ Set.mem_range_self j
  rcases hj with hj | ⟨q,hq⟩
  · exact hj.symm ▸ hik
  · exact hq ▸ ha q

variable (p) in
/-- Bird's equation (1) : `x^(p)_ij = (-1)^p ∑ { f[iα, jα] | α ∈ S_p(βᵢ) }`. -/
abbrev Eq1 : Prop :=
  (Spec.stepEntry A)^[p] A = .of fun i j ↦ (-1) ^ p * ∑ α ∈ S p i, bminor A i j α

/-! ## Equations (2) and (3): substituting the induction hypothesis -/

/-- Bird's equation (2), assuming equation (1) at `p` as the induction hypothesis. -/
theorem paper_eq2 (i : Fin n) (hEq1 : Eq1 A p) :
    (-∑ k ∈ Finset.Ioi i, (Spec.stepEntry A)^[p] A k k) =
      (-1) ^ (p + 1) * ∑ α ∈ S (p + 1) i, pminor A α := by
  calc
    (-∑ k ∈ Finset.Ioi i, (Spec.stepEntry A)^[p] A k k) =
        (-1) ^ (p + 1) * ∑ k ∈ Finset.Ioi i, ∑ α ∈ S p k, bminor A k k α := by
      simp only [hEq1, Matrix.of_apply, ← Finset.mul_sum]
      ring
    _ = (-1) ^ (p + 1) * ∑ α ∈ S (p + 1) i, pminor A α := by
      rw [S_succ_eq_biUnion, Finset.sum_biUnion]
      · congrm (((-1) ^ (p + 1) * ∑ k ∈ Finset.Ioi i, ?_))
        symm
        exact Finset.sum_image fun _ _ _ _ hαβ => (Fin.cons_inj.mp hαβ).2
      · intro x _ y _ hne
        apply Finset.disjoint_left.mpr
        intro z hx hy
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b,_,h⟩ := Finset.mem_image.mp hy
        exact hne (Fin.cons_inj.mp h).1.symm

/-- Bird's equation (3), assuming equation (1) at `p` as the induction hypothesis. -/
theorem paper_eq3 (i j : Fin n) (hEq1 : Eq1 A p) :
    ((Spec.stepEntry A)^[p + 1] A) i j =
      (-1) ^ (p + 1) * (∑ α ∈ S (p + 1) i, pminor A α * A i j -
        ∑ k ∈ Finset.Ioi i, ∑ α ∈ S p i, bminor A i k α * A k j) := by
  simp_rw [iterate_succ_apply', Spec.stepEntry_eq, Matrix.of_apply, paper_eq2 _ _ hEq1, hEq1,
    Matrix.of_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  ring

/-! ## Equation (5): first-column Laplace expansion -/

/-- Bird's equation (5) -/
theorem paper_eq5 (i j : Fin n) :
    ∑ α ∈ S (p + 1) i, bminor A i j α =
      ∑ α ∈ S (p + 1) i, pminor A α * A i j -
      ∑ α ∈ S (p + 1) i, ∑ t : Fin (p + 1), bminor A i (α t) (t.removeNth α) * A (α t) j := calc
  _ = ∑ α ∈ S (p + 1) i, (pminor A α * A i j -
        ∑ t : Fin (p + 1), bminor A i (α t) (t.removeNth α) * A (α t) j) := by
      exact Finset.sum_congr rfl <| by simp [det_bordered_expand]
  _ = ∑ α ∈ S (p + 1) i, pminor A α * A i j -
        ∑ α ∈ S (p + 1) i, ∑ t : Fin (p + 1), bminor A i (α t) (t.removeNth α) * A (α t) j := by
    rw [Finset.sum_sub_distrib]

/-! ## Comparing equations (3) and (5): reindex by sorted insert/delete -/

/-- The off-diagonal sums in Bird's equations (3) and (5) agree. -/
theorem paper_eq3_eq5_off_diag (i j : Fin n) :
    ∑ k ∈ Finset.Ioi i, ∑ α ∈ S p i, bminor A i k α * A k j =
      ∑ α' ∈ S (p + 1) i, ∑ t : Fin (p + 1), bminor A i (α' t) (t.removeNth α') * A (α' t) j := by
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_product']
  -- The right-hand summand is the left-hand summand composed with the deletion map
  --
  --   d (α, t) := (t.removeNth α, α t).
  --
  -- This map is injective, and every left-hand summand outside its image is zero,
  -- so `sum_of_injOn` applies.
  symm
  refine Finset.sum_of_injOn (fun ⟨α, k⟩ ↦ ⟨k.removeNth α, α k⟩) ?_ ?_ ?_ ?_
  · simp only [Set.InjOn, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ,
      and_true, Finset.mem_coe, Prod.mk.injEq, and_imp, Prod.forall, mem_S_iff, bird_cons]
    intros α k hi hiα α' k' hj hiα' hremove hvalue
    suffices hrange : Set.range α = Set.range α' by
      rw [hiα.range_inj hiα'] at hrange
      subst α'
      exact ⟨rfl, hiα.injective hvalue⟩
    calc
      _ = Set.insert (α k) (Set.range (k.removeNth α)) := by
        exact bird_range α k
      _ = Set.insert (α' k') (Set.range (k'.removeNth α')) := by
        rw [hvalue, hremove]
      _ = Set.range α' := by
        exact (bird_range α' k').symm
  · rintro ⟨α, t⟩ hα
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true,
      Finset.mem_coe, Finset.coe_Ioi, Set.mem_Ioi, mem_S_iff, bird_cons] at hα ⊢
    obtain ⟨hbound, hmono⟩ := hα
    exact ⟨⟨fun q => hbound (t.succAbove q), hmono.comp (Fin.strictMono_succAbove t)⟩, hbound t⟩
  · rintro ⟨α, k⟩ htarget hnotmem
    simp only [Finset.mem_product, Finset.mem_Ioi] at htarget
    obtain ⟨hα, hk⟩ := htarget
    by_cases hoccurs : k ∈ Set.range α
    · -- The border column `k` is repeated among the columns indexed by `α` and
      -- so the bordered minor is 0.
      rw [bminor_eq_zero_of_mem_range A α i hoccurs, zero_mul]
    · exfalso; apply hnotmem
      obtain ⟨t, ht⟩ := exists_insertNth_mem_S hα hk hoccurs
      exact ⟨(t.insertNth k α, t), by simpa using ht, by simp⟩
  · simp

/-! ## Bird's Equation (1) -/
theorem paper_eq1 : Eq1 A p := by
  induction p with
  | zero =>
    ext i j
    simp [iterate_zero_apply, S_zero, bminor]
  | succ p ih =>
    ext i j
    rw [Matrix.of_apply, paper_eq3 A i j ih, paper_eq5 A, paper_eq3_eq5_off_diag A]

/-! ## instantiating equation (1) to prove Theorem 1 -/

/-- Bird's Theorem 1 -/
theorem birdDetSpec_eq_det (A : Matrix (Fin n) (Fin n) R) :
    Matrix.det A = Spec.birdDet A := by
  cases n with
  | zero => simp
  | succ k =>
    have : ∑ α ∈ S k 0, bminor A 0 0 α = A.det := by simp [bminor,bird_id]
    rw [Spec.birdDetSpec_succ, paper_eq1, Matrix.of_apply, ← mul_assoc, ← pow_add]; aesop
end BirdDet

#print axioms BirdDet.bird_cycle
#print axioms BirdDet.bird_tail
#print axioms BirdDet.bird_skip
#print axioms BirdDet.bird_id
#print axioms BirdDet.bird_cons
#print axioms BirdDet.bird_full
#print axioms BirdDet.bird_range
#print axioms BirdDet.Spec.stepEntry
#print axioms BirdDet.Spec.birdDet
#print axioms BirdDet.Spec.stepEntry_eq
#print axioms BirdDet.Spec.birdDetSpec_zero
#print axioms BirdDet.Spec.birdDetSpec_succ
#print axioms BirdDet.bminor
#print axioms BirdDet.pminor
#print axioms BirdDet.det_submatrix_removeNth_eq_sign_mul_bminor
#print axioms BirdDet.det_bordered_expand
#print axioms BirdDet.bminor_eq_zero_of_mem_range
#print axioms BirdDet.S
#print axioms BirdDet.mem_S_iff
#print axioms BirdDet.S_zero
#print axioms BirdDet.S_zero_eq_singleton
#print axioms BirdDet.S_succ_eq_biUnion
#print axioms BirdDet.exists_insertNth_mem_S
#print axioms BirdDet.Eq1
#print axioms BirdDet.paper_eq2
#print axioms BirdDet.paper_eq3
#print axioms BirdDet.paper_eq5
#print axioms BirdDet.paper_eq3_eq5_off_diag
#print axioms BirdDet.paper_eq1
#print axioms BirdDet.birdDetSpec_eq_det
