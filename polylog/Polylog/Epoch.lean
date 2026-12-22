import Polylog.Motion
import Mathlib.Data.Finset.Sort

/-! No dyadic clock grid. Retain the witness times for marked rows,
insert time zero and repeat the final observation as needed. -/
namespace Polylog.Motion
open Finset
variable {A : Type}

def tick (T : Finset ℕ) (N i : ℕ) : ℕ :=
  if i = 0 then 0 else
    if hi : i-1 < T.card then (T.orderIsoOfFin rfl ⟨i-1,hi⟩).val else N

theorem tick_facts (T : Finset ℕ) {N : ℕ} (h : ∀ t ∈ T, t ≤ N) :
    Monotone (tick T N) ∧ (∀ i, tick T N i ≤ N) ∧
    ∀ t ∈ T, ∃ i ≤ T.card, tick T N i = t := by
  have up (i : Fin T.card) := h _ (T.orderIsoOfFin rfl i).property
  have bound (i : ℕ) : tick T N i ≤ N := by
    unfold tick
    split
    · omega
    split
    · exact up _
    · exact le_rfl
  refine ⟨?_,bound,?_⟩
  · intro i j ij
    by_cases hi : i = 0
    · simp [tick,hi]
    have hj : j ≠ 0 := by omega
    by_cases lt : j-1 < T.card
    · have lt' : i-1 < T.card := by omega
      simp only [tick,hi,hj,ite_false,dite_eq_left lt,dite_eq_left lt']
      exact (T.orderIsoOfFin rfl).monotone (show (⟨i-1,lt'⟩ : Fin T.card) ≤
        ⟨j-1,lt⟩ from Nat.sub_le_sub_right ij 1)
    · rw [show tick T N j = N by simp [tick,hj,lt]]
      exact bound i
  · intro t ht
    let x := (T.orderIsoOfFin rfl).symm ⟨t,ht⟩
    refine ⟨x.val+1,x.isLt,?_⟩
    simp only [tick,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,dite_eq_left x.isLt,Fin.eta]
    exact congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨t,ht⟩)

theorem compressed (S : Finset A) (f : ℕ → A → ℚ) (c : ℕ → ℚ)
    (N h : ℕ) (η Δ : ℚ) (en : 0 ≤ η)
    (clock : ∀ i j, i ≤ j → j ≤ N → energy S f i (fun _ => j) ≤ c j-c i + η)
    (span : ∀ i ≤ N, c i - c 0 ≤ Δ)
    (t : A → ℕ) (endTime : ∀ a ∈ S, t a ≤ N) (few : (S.image t).card ≤ 2^h) :
    energy S f 0 t ≤ ((h:ℚ)+1)^2 * (Δ + 2^h*η) := by
  let T := S.image t
  let z := tick T N
  obtain ⟨mono,bound,onto⟩ := tick_facts T (N := N) (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact endTime a ha)
  have init : z 0 = 0 := by simp [z,tick]
  have C (i j : ℕ) (ij : i ≤ j) :
      energy S (fun k => f (z k)) i (fun _ => j) ≤
        (c (z j)+j*η) - (c (z i)+i*η) := by
    rcases ij.eq_or_lt with rfl|lt
    · simp [energy]
    · refine (clock _ _ (mono ij) (bound j)).trans ?_
      have a : (i:ℚ)+1 ≤ j := by exact_mod_cast lt
      linarith [mul_le_mul_of_nonneg_right a en]
  classical
  let u := fun a => if ha : a ∈ S then (onto (t a) (mem_image_of_mem t ha)).choose else 0
  have E (a) (ha : a ∈ S) : u a ≤ T.card ∧ z (u a) = t a := by
    simp only [u,dite_eq_left ha]
    exact (onto (t a) (mem_image_of_mem t ha)).choose_spec
  have b (a) : 0 ≤ u a ∧ u a ≤ 0+2^h := by
    by_cases ha : a ∈ S
    · exact ⟨Nat.zero_le _,by rw [zero_add]; exact (E a ha).1.trans few⟩
    · simp [u,ha]
  have eq : energy S f 0 t = energy S (fun k => f (z k)) 0 u := by
    refine sum_congr rfl fun a ha => ?_
    dsimp only
    rw [init,(E a ha).2]
  rw [eq]
  refine (maximal S _ (fun k => c (z k)+k*η) C h 0 u b).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [zero_add,init,Nat.cast_zero,zero_mul,add_zero,Nat.cast_pow,Nat.cast_ofNat]
  linarith [span _ (bound (2^h))]

end Polylog.Motion
