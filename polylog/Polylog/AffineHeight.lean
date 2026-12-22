import Polylog.BudgetBits
import Polylog.Columns

/-! Rational height under the affine constructors. Repeated terms
stay separate until the existing coalescing proof is applied. -/
namespace Polylog.Height
variable {k n : ℕ}

theorem one (k : ℕ) : Height k 1 := by
  apply Height.mono (a := 0) _ (Nat.zero_le _)
  norm_num [Height]

theorem natural (h : n ≤ 2^k) : Height k (n : ℚ) := by
  constructor
  · simpa using (one_le_pow₀ (show (1:ℕ) ≤ 2 by decide) (n := k))
  · rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast h

theorem reciprocal (h : n ≤ 2^k) : Height k (n : ℚ)⁻¹ := by
  by_cases e : n = 0
  · simpa [e] using zero k
  have pos := Nat.pos_of_ne_zero e
  refine ⟨by rw [Rat.inv_natCast_den_of_pos pos]; exact h,?_⟩
  have le : (1:ℚ) ≤ n := by exact_mod_cast pos
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℚ)⁻¹)]
  exact (inv_le_one_of_one_le₀ le).trans (one_le_pow₀ (by norm_num))

end Polylog.Height

namespace Polylog.Shared.LP
open Finset
variable {V I : Type}

def Light (k : ℕ) (x : Aff V) := Height k x.constant ∧ ∀ t ∈ x.terms, Height k t.1

def LightRows (k : ℕ) (L : Rows V) := ∀ f ∈ L, Light k f

namespace Light
variable {x y : Aff V} {q : ℚ} {a b k : ℕ}

theorem mono (h : Light a x) (le : a ≤ b) : Light b x :=
  ⟨h.1.mono le,fun t m => (h.2 t m).mono le⟩

theorem lit (h : Height k q) : Light k (Aff.lit (V := V) q) :=
  ⟨h,by simp [Aff.lit]⟩

theorem entry (i : ℕ) (u v : V) : Light 0 (Aff.entry i u v) :=
  ⟨Height.zero _,by simp [Aff.entry,Height.one]⟩

theorem mass (i : ℕ) : Light 0 (Aff.mass (V := V) i) :=
  ⟨Height.zero _,by simp [Aff.mass,Height.one]⟩

theorem times (hq : Height a q) (h : Light b x) : Light (a+b) (Aff.times q x) := by
  refine ⟨hq.mul h.1,?_⟩
  intro t m
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  exact hq.mul (h.2 _ hs)

theorem add (p : Light a x) (r : Light b y) : Light (a+b+1) (x.add y) := by
  refine ⟨p.1.add r.1,?_⟩
  intro t m
  rcases List.mem_append.mp m with hx|hy
  · exact (p.2 _ hx).mono (by omega)
  · exact (r.2 _ hy).mono (by omega)

theorem sub (p : Light a x) (r : Light b y) : Light (a+b+1) (x.sub y) := by
  simpa only [zero_add,Aff.sub] using p.add (times (Height.one 0).neg r)

theorem moved (g : ℕ → ℕ) (p : Light a x) : Light a (x.move g) := by
  refine ⟨p.1,?_⟩
  intro t m
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  exact p.2 s hs

theorem collect (f : V → Aff V) (l : List V) (h : ∀ i ∈ l, Light k (f i)) :
    Light (l.length*(k+1)) (Aff.collect f l) := by
  induction l with
  | nil => exact lit (Height.zero _)
  | cons i l ih =>
    rw [Aff.collect,List.length_cons,Nat.succ_mul]
    exact ((h i (List.mem_cons_self ..)).add
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).mono (by omega)

theorem total [LinearOrder V] [Fintype V] (S : Finset V) {f : V → Aff V}
    (h : ∀ i ∈ S, Light k (f i)) :
    Light (Fintype.card V*(k+1)) (Aff.total S f) := by
  unfold Aff.total
  apply (collect f (S.sort (· ≤ ·)) (fun i hi => h i ((mem_sort ..).mp hi))).mono
  rw [length_sort]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

end Light

namespace LightRows
variable {L R : Rows V} {a b k : ℕ} {x y : Aff V}

theorem mono (h : LightRows a L) (le : a ≤ b) : LightRows b L :=
  fun f hf => (h f hf).mono le

theorem append (h : LightRows k L) (g : LightRows k R) : LightRows k (L ++ R) :=
  fun f hf => (List.mem_append.mp hf).elim (h f) (g f)

theorem flat {l : List I} {f : I → Rows V} (h : ∀ i ∈ l, LightRows k (f i)) :
    LightRows k (l.flatMap f) := by
  intro r hr
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hr
  exact h i hi r mem

theorem each [LinearOrder V] {S : Finset V} {f : V → Rows V}
    (h : ∀ i ∈ S, LightRows k (f i)) : LightRows k (LP.each S f) :=
  flat fun i hi => h i ((mem_sort ..).mp hi)

theorem moved (g : ℕ → ℕ) (h : LightRows k L) : LightRows k (move g L) := by
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  exact (h x hx).moved g

theorem le (p : Light a x) (q : Light b y) (bound : a+b+1 ≤ k) :
    LightRows k (leRow x y) := by
  intro f hf
  obtain rfl : f = x.sub y := List.mem_singleton.mp hf
  exact (p.sub q).mono bound

theorem eq (p : Light a x) (q : Light b y) (bound : a+b+1 ≤ k) :
    LightRows k (eqRow x y) := append (le p q bound) (le q p (by omega))

end LightRows
end Polylog.Shared.LP
