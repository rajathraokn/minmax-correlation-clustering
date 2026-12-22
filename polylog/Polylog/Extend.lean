import Polylog.Shared
import Polylog.Labels

/-! Replace certificates of LP infeasibility by an extended formulation.
A failed search passes its query blocks back to the supplying metric.
There are no coefficients computed from old optimum points. -/
namespace Polylog.Shared
open Finset
variable {V I : Type}

def scale (a : ℚ) (x : Matrix V) : Matrix V := fun u v => a*x u v
def mean (A D : Finset V) (x : Matrix V) :=
  (∑ u ∈ A, ∑ v ∈ D, x u v) / ((A.card:ℚ)*D.card)

theorem mean_scale (A D : Finset V) (x : Matrix V) (a : ℚ) :
    mean A D (scale a x) = a*mean A D x := by
  simp only [scale,mean,← mul_sum,mul_div_assoc]

structure Query (V : Type) where
  A : Finset V
  D : Finset V
  left : A.Nonempty
  right : D.Nonempty

namespace Query
variable (i : Query V)
def score (x : Matrix V) := mean i.A i.D x - 100*(mean i.A i.A x + mean i.D i.D x)
def distinguished (m : ℚ) (X : Matrix V) :=
  9/10*m ≤ mean i.A i.D X ∧ mean i.A i.A X + mean i.D i.D X ≤ m/100

theorem score_scale (a : ℚ) (x : Matrix V) : i.score (scale a x) = a*i.score x := by
  simp only [score,mean_scale]
  ring

theorem lift (f : V → ℕ) :
    let m := Labels.mass f i.A i.D
    i.score (Labels.dis f) ≤ m ∧ 0 ≤ m ∧ m ≤ 1 ∧
    i.distinguished m (scale m (Labels.dis f)) := by
  obtain ⟨le,nn,ub,lo,hi⟩ := Labels.lift f i.left i.right
  refine ⟨le,nn,ub,?_⟩
  rw [distinguished,mean_scale,mean_scale,mean_scale,← mul_add]
  exact ⟨lo,hi⟩

theorem rescale {m a : ℚ} {X : Matrix V} (ha : 0 ≤ a)
    (ok : i.distinguished m X) : i.distinguished (a*m) (scale a X) := by
  obtain ⟨l,r⟩ := ok
  rw [distinguished,mean_scale,mean_scale,mean_scale]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l ha,
    mul_le_mul_of_nonneg_left r ha]

/-- The anchor estimates have ample slack at the chosen constants. -/
theorem gap {E : ℚ} (he : 0 < E) (x : Matrix V)
    (low : 4096*E/10 - (E/4096)/50 ≤ mean i.A i.D x)
    (l : mean i.A i.A x ≤ 6*(E/4096)+(E/4096)/50)
    (r : mean i.D i.D x ≤ 6*(E/4096)+(E/4096)/50) :
    128*E ≤ i.score x := by
  unfold score
  linarith

end Query

/-- Constraints inherited by one normalized query. The two arguments
are its absolute mass and its absolute (scaled) distance matrix. -/
abbrev System (V : Type) := ℚ → Matrix V → Prop

def Homogeneous (K : System V) :=
  ∀ m X, K m X → ∀ a : ℚ, 0 ≤ a → K (a*m) (scale a X)

/-- One set of witnesses per query. All descendants use absolute
mass variables, so each constraint is homogeneous and linear. -/
def retain (i : Query V) (K : System V) : System V := fun h d =>
  ∃ (m : ℚ) (X : Matrix V), 0 ≤ m ∧ m ≤ h ∧ i.score d ≤ m ∧
    (∀ u v, X u v ≤ d u v) ∧ i.distinguished m X ∧ K m X

theorem retain_homogeneous {i : Query V} {K : System V} (hk : Homogeneous K) :
    Homogeneous (retain i K) := by
  rintro h d ⟨m,X,nn,le,sc,link,sep,ok⟩ a ha
  refine ⟨a*m,scale a X,mul_nonneg ha nn,mul_le_mul_of_nonneg_left le ha,?_,
    fun u v => mul_le_mul_of_nonneg_left (link u v) ha, i.rescale ha sep,hk _ _ ok _ ha⟩
  rw [Query.score_scale]
  exact mul_le_mul_of_nonneg_left sc ha

theorem retain_valid (i : Query V) {K : System V} (hk : Homogeneous K)
    (f : V → ℕ) (valid : K 1 (Labels.dis f)) :
    retain i K 1 (Labels.dis f) := by
  let m := Labels.mass f i.A i.D
  obtain ⟨sc,nn,le,sep⟩ := i.lift f
  refine ⟨m,scale m (Labels.dis f),nn,le,sc,?_,sep,?_⟩
  · intro u v
    exact mul_le_of_le_one_left (by unfold Labels.dis; split <;> norm_num) le
  · simpa only [mul_one] using hk _ _ valid m nn

/-- The active joint problem uses one fixed mass α = r/32 = 128E.
The supplier must also require its positive budget on the shared t. -/
def Joint (Q : I → Query V) (K : I → System V) (budget : Matrix V → Prop)
    (Y : Finset V) (d₀ : Matrix V) (E b : ℚ) :=
  ∃ t, budget t ∧ Trial Y E b d₀ t ∧
    ∀ i, ∃ e, K i 1 e ∧ (Q i).distinguished 1 e ∧
      ∀ u v, 128*E * e u v ≤ t u v

/-- All retained blocks among the queries are conjoined in the parent.
At the next observation t=d is a witness if the epoch survived. -/
theorem reuse {Q : I → Query V} {K : I → System V} (hk : ∀ i, Homogeneous (K i))
    {budget : Matrix V → Prop} {d d₀ : Matrix V} {E b : ℚ} {Y : Finset V}
    (he : 0 < E) (feasible : budget d) (nn : ∀ u v, 0 ≤ d u v)
    (close : ∑ u ∈ Y, ∑ v ∈ Y, (d u v-d₀ u v)^2 ≤ b^2*E^2/100)
    (gap : ∀ i, 128*E ≤ (Q i).score d)
    (kept : ∀ i, retain (Q i) (K i) 1 d) : Joint Q K budget Y d₀ E b := by
  refine ⟨d,feasible,old_trial he close,fun i => ?_⟩
  obtain ⟨m,X,_,_,sc,link,sep,ok⟩ := kept i
  have le := (gap i).trans sc
  have pm : 0 < m := lt_of_lt_of_le (by positivity) le
  have a := hk i _ _ ok m⁻¹ (by positivity)
  have s := (Q i).rescale (inv_nonneg.mpr pm.le) sep
  rw [inv_mul_cancel₀ pm.ne'] at a s
  refine ⟨scale m⁻¹ X,a,s,fun u v => ?_⟩
  unfold scale
  rw [← mul_assoc,← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (link u v) (by positivity : 0 ≤ 128*E/m)).trans
    (mul_le_of_le_one_left (nn u v) ((div_le_iff₀ pm).mpr (by simpa using le)))

end Polylog.Shared

