import Polylog.Mask

/-! Averages over whole balls. Only a lower bound on cardinality
is used. No assumption of equal anchor sizes is needed. -/
namespace Polylog.Shared
open Finset
variable {V : Type} {Y A D : Finset V} {d : Matrix V} {G : Graph V} {B : ℚ}

def avg (S : Finset V) (f : V → ℚ) := (∑ a ∈ S, f a) / S.card

theorem avg_mono {f g : V → ℚ} (h : ∀ a ∈ A, f a ≤ g a) : avg A f ≤ avg A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_add (A : Finset V) (f g : V → ℚ) :
    avg A (fun a => f a + g a) = avg A f + avg A g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_const (h : A.Nonempty) (x : ℚ) : avg A (fun _ => x) = x := by
  have hn : (0:ℚ) < A.card := by exact_mod_cast h.card_pos
  simp only [avg,sum_const,nsmul_eq_mul]
  field_simp

theorem avg_le {f : V → ℚ} {t : ℚ} (h : A.Nonempty) (b : ∀ a ∈ A, f a ≤ t) :
    avg A f ≤ t :=
  (avg_mono (g := fun _ => t) b).trans_eq (avg_const h t)

theorem mean_eq (d : Matrix V) (A D : Finset V) :
    mean A D d = avg A (fun a => avg D (d a)) := by
  simp only [mean,avg,div_eq_mul_inv,← sum_mul]
  ring

variable (p : Basic G B Y 1 d) {x z : V}

include p in
theorem Basic.sym (hx : x ∈ Y) (hz : z ∈ Y) : d x z = d z x :=
  p.2.2.2.1 x hx z hz

include p in
theorem Basic.tri {y : V} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) :
    d x z ≤ d x y + d y z :=
  p.2.2.2.2.1 x hx y hy z hz

include p in
theorem Basic.radial {u : V} (hu : u ∈ Y) (hx : x ∈ Y) (hz : z ∈ Y) :
    |d u x - d u z| ≤ d x z := by
  rw [abs_le]
  constructor <;> linarith only [p.tri hu hx hz,p.tri hu hz hx,p.sym hx hz]

include p in
theorem Basic.mean_lip (ha : A.Nonempty) (sub : A ⊆ Y) (hx : x ∈ Y) (hz : z ∈ Y) :
    |avg A (d x) - avg A (d z)| ≤ d x z := by
  have le (u v) (hu : u ∈ Y) (hv : v ∈ Y) :
      avg A (d u) ≤ d u v + avg A (d v) := by
    have h := avg_mono (A := A) (f := d u) (g := fun a => d u v + d v a)
      (fun a h => p.tri hu hv (sub h))
    rwa [avg_add _ (fun _ => d u v) (d v),avg_const ha] at h
  rw [abs_le]
  constructor <;> linarith only [le x z hx hz, le z x hz hx,p.sym hx hz]

include p in
theorem Basic.bridge (ha : A.Nonempty) (hd : D.Nonempty) (sa : A ⊆ Y) (sd : D ⊆ Y)
    (hx : x ∈ Y) (hz : z ∈ Y) :
    |mean A D d - d x z| ≤ avg A (d x) + avg D (d z) := by
  have l : avg A (fun a => avg D (d a)) ≤
      avg A (fun a => d x a + (d x z + avg D (d z))) := by
    refine avg_mono fun a h => ?_
    have ah := sa h
    linarith only [(abs_le.mp (p.mean_lip hd sd ah hz)).2,p.tri ah hx hz,p.sym ah hx]
  have r : avg A (fun _ => d x z) ≤
      avg A (fun a => d x a + (avg D (d a) + avg D (d z))) := by
    refine avg_mono fun a h => ?_
    have ah := sa h
    have b : avg D (fun _ => d a z) ≤ avg D (fun v => d a v + d z v) :=
      avg_mono fun v hv => by linarith only [p.tri ah (sd hv) hz,p.sym (sd hv) hz]
    rw [avg_const hd,avg_add _ (d a) (d z)] at b
    linarith only [b,p.tri hx ah hz]
  rw [avg_add _ (d x) (fun _ => d x z + avg D (d z)),avg_const ha] at l
  rw [avg_const ha,avg_add _ (d x) (fun a => avg D (d a) + avg D (d z)),
    avg_add _ (fun a => avg D (d a)) (fun _ => avg D (d z)),avg_const ha] at r
  rw [mean_eq,abs_le]
  constructor <;> linarith only [l,r]

include p in
theorem Basic.via (ha : A.Nonempty) (sa : A ⊆ Y) (hx : x ∈ Y) (hz : z ∈ Y) :
    d x z ≤ avg A (d x)+avg A (d z) := by
  have h : avg A (fun _ => d x z) ≤ avg A (fun a => d x a+d z a) :=
    avg_mono fun a h => by linarith only [p.tri hx (sa h) hz,p.sym (sa h) hz]
  rwa [avg_const ha,avg_add _ (d x) (d z)] at h

end Polylog.Shared
