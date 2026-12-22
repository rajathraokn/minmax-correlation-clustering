import Polylog.MatrixSolve
import Polylog.BudgetLog

/-! A rational step preserving both directions along a line.
Choose the nearest zero of any changing expression, even if it
is a coordinate rather than an inequality. -/
namespace Polylog.Exact.Faces
open Finset
variable {I : Type} [Fintype I]

theorem nearest_zero (a b : I → ℚ) (mov : ∃ i, b i ≠ 0) :
    ∃ t : ℚ, (∃ i, b i ≠ 0 ∧ a i + t*b i = 0) ∧ ∀ i, |t*b i| ≤ |a i| := by
  let L := univ.filter (fun i => b i ≠ 0)
  have ne : L.Nonempty := by
    obtain ⟨i,hi⟩ := mov
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,best⟩ := exists_min_image L (fun i => |-(a i)/b i|) ne
  have nz := (mem_filter.mp hj).2
  refine ⟨-(a j)/b j,⟨j,nz,by rw [div_mul_cancel₀ _ nz,add_neg_cancel]⟩,?_⟩
  intro i
  by_cases z : b i = 0
  · simp [z]
  have le := mul_le_mul_of_nonneg_right
    (best i (mem_filter.mpr ⟨mem_univ _,z⟩)) (abs_nonneg (b i))
  rwa [← abs_mul,← abs_mul,div_mul_cancel₀ _ z,abs_neg] at le

end Polylog.Exact.Faces

/-! A maximal set of equalities among optimum points determines
a unique vector. In addition to original rows we may fix a coordinate
to zero. This removes any need for compactness or a bounded domain. -/
namespace Polylog.Exact.Faces
open Finset
variable {I K : Type} (R : I → Row K) (p : Row K)

def flag : I ⊕ K → Row K
  | .inl i => R i
  | .inr j => fun x => x j

def Meets (s : Finset (I ⊕ K)) (x : Point K) :=
  (∀ i, R i x ≤ 0) ∧ ∀ i ∈ s, flag R i x = 0

def Rigid (s : Finset (I ⊕ K)) :=
  ∀ v : Point K, (∀ i ∈ s, flag R i v = flag R i blank) → v = blank

def HasCost (c : ℚ) (s : Finset (I ⊕ K)) := ∃ x, Meets R s x ∧ p x = c

variable {R p} {s u : Finset (I ⊕ K)} {x : Point K} {c : ℚ}

theorem flag_straight (lin : ∀ i, Straight (R i)) (i) : Straight (flag R i) := by
  cases i with
  | inl i => exact lin i
  | inr j => intro _ _ _ _; rfl

theorem down (sub : s ⊆ u) (ok : Meets R u x) : Meets R s x :=
  ⟨ok.1,fun i hi => ok.2 i (sub hi)⟩

theorem has_down (sub : s ⊆ u) (ok : HasCost R p c u) : HasCost R p c s := by
  obtain ⟨y,h,eq⟩ := ok
  exact ⟨y,down sub h,eq⟩

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
theorem two_sided (lin : ∀ i, Straight (R i)) (ok : Meets R s x)
    {v : Point K} (ker : ∀ i ∈ s, flag R i v = flag R i blank) (nz : v ≠ blank) :
    ∃ t, Meets R s (shift x v blank t) ∧ Meets R s (shift x v blank (-t)) ∧
      ∃ i, i ∉ s ∧ flag R i (shift x v blank t) = 0 := by
  let a := fun i => flag R i x
  let b := fun i => flag R i v - flag R i blank
  have mov : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact nz (funext fun j => sub_eq_zero.mp (h (.inr j)))
  obtain ⟨t,⟨i,hi,e⟩,bound⟩ := nearest_zero a b mov
  have use (d : ℚ) (hd : ∀ j, d*b j ≤ |a j|) : Meets R s (shift x v blank d) := by
    constructor
    · intro l
      have le : d*(R l v - R l blank) ≤ |R l x| := hd (.inl l)
      rw [abs_of_nonpos (ok.1 l)] at le
      rw [lin l x v blank d]
      linarith only [le]
    · intro j hj
      rw [flag_straight lin j x v blank d,ker j hj,sub_self,mul_zero,add_zero]
      exact ok.2 j hj
  refine ⟨t,use t (fun j => (le_abs_self _).trans (bound j)),use (-t) ?_,i,?_,?_⟩
  · intro j
    rw [neg_mul]
    exact (neg_le_abs _).trans (bound j)
  · intro mem
    exact hi (sub_eq_zero.mpr (ker i mem))
  · rw [flag_straight lin i x v blank t]
    exact e

theorem rigid_of_maximal (lin : ∀ i, Straight (R i)) (cost : Straight p)
    (att : HasCost R p c s) (low : ∀ z, Meets R s z → c ≤ p z)
    (maxi : ∀ i, HasCost R p c (insert i s) → i ∈ s) :
    Rigid R s := by
  intro v ker
  by_contra nz
  obtain ⟨x,ok,eq⟩ := att
  obtain ⟨t,left,right,i,absent,hit⟩ := two_sided lin ok ker nz
  have h := low _ left
  have g := low _ right
  apply absent
  apply maxi
  refine ⟨shift x v blank t,⟨left.1,?_⟩,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact hit
    · exact left.2 j m
  · rw [cost x v blank t] at h ⊢
    rw [cost x v blank (-t)] at g
    linarith only [h,g,eq]

end Polylog.Exact.Faces
