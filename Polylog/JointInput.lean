import Polylog.Executable
import Polylog.MatrixHeight

/-! A sharper invariant than recursively bounding the bit length
of every rational radius. All scales are reciprocals of integers. -/
namespace Polylog.Fund
open Work Shared Anchor Sheet
variable {V : Type} [LinearOrder V]

def UnitFraction (x : ℚ) := ∃ q : ℕ, x*q = 1

namespace UnitFraction
variable {x : ℚ}

theorem divide (h : UnitFraction x) (m : ℕ) (hm : 0 < m) : UnitFraction (x/m) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨m*n,?_⟩
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity),hn]

theorem height (h : UnitFraction x) {Z k : ℕ} (ge : 1 ≤ x*Z) (cap : Z ≤ 2^k) :
    Height k x := by
  obtain ⟨n,hn⟩ := h
  have pos : 0 < (n:ℚ) := by
    by_contra! h
    have := le_antisymm h (Nat.cast_nonneg n)
    simp [this] at hn
  have eq : x = (n:ℚ)⁻¹ := by rw [← one_div,eq_div_iff pos.ne']; exact hn
  have hx : 0 < x := by rw [eq]; positivity
  have le : (n:ℚ) ≤ Z := (mul_le_mul_iff_right₀ hx).mp (hn.le.trans ge)
  rw [eq]
  exact Height.reciprocal ((show n ≤ Z by exact_mod_cast le).trans cap)

theorem radius {r : Request V} (h : UnitFraction r.τ) (D : Schedule V) (j : ℕ) :
    UnitFraction (D.scene r j).radius := by
  obtain ⟨n,hn⟩ := h
  refine ⟨((2:ℕ)^24)^j*n,?_⟩
  rw [Nat.cast_mul,← mul_assoc]
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (D.scene r j).radius * ((2:ℚ)^24)^j = r.τ from D.radius r j,hn]

omit [LinearOrder V] in
theorem window (T : Table V) : UnitFraction (T.width/4) := by
  refine ⟨48*T.slots,?_⟩
  push_cast
  linarith only [T.fit]

end UnitFraction

variable [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem Track.fraction (p : Track G b k L x a r u) : UnitFraction r.τ := by
  induction p with
  | root => exact ⟨2,by change (1/2:ℚ) * (2:ℕ) = 1; norm_num⟩
  | @step a r s t w z prior c ih =>
    cases c with
    | @old j a path yes ns =>
      change UnitFraction (((w.data.schedule (chooseScale G.verts.card b) r).scene r j).radius / 65536)
      simpa only [Nat.cast_ofNat] using
        (ih.radius (w.data.schedule (chooseScale G.verts.card b) r) j).divide 65536 (by decide)
    | window a x path yes ns => exact UnitFraction.window (full w.ready a)

end Polylog.Fund

namespace Polylog.Work.Scale

theorem Valid.z_digits {A : Scale} (h : A.Valid) : A.Z ≤ 2^(A.L*(A.ν+150)) := by
  have high : A.H ≤ 2^A.L := Nat.pow_le_pow_right (by decide) (pad_log A)
  rw [pow_mul]
  have pos := h.hl
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 10^5*A.L)).trans (h.large high).2.1

end Polylog.Work.Scale

namespace Polylog.Fund.Sheet
open Shared Work Anchor Shared.LP
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j)
include h

theorem Ready.priceHeight (j : ℕ) :
    Height (2*A.L) (((D.schedule A r).scene r j).b) := by
  let F := D.frame A
  have v : F.Valid A := h.align.params
  have s : F.s A (j+1) ≤ 2^(2*A.L) :=
    (v.small _).trans (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans v.bound))
  exact Height.natural ((Quota.parameters (F.s A (j+1))).2.2.trans
    (max_le (one_le_pow₀ (by decide)) s))

include a in
theorem Ready.radiusHeight (p : UnitFraction r.τ) :
    Height (A.L*(A.ν+150)) (((D.schedule A r).scene r j).radius / 4096) := by
  let F := (D.schedule A r).scene r j
  have u : UnitFraction (F.radius / 4096) := by
    simpa only [Nat.cast_ofNat] using (p.radius (D.schedule A r) j).divide 4096 (by decide)
  refine u.height (Z := A.Z) ?_ h.align.params.params.z_digits
  have ge : 1 ≤ F.ρ * (A.Z:ℚ) := h.radius_bound a
  change 1 ≤ (F.radius / 4096) * (A.Z:ℚ)
  rw [Scene.radius]
  linarith only [ge]

def jointDigits (A : Scale) (q : ℕ) := q + 2*A.L + A.L*(A.ν+150)

theorem Ready.numbers {q : ℕ} (p : UnitFraction r.τ) (g : Numbers q P.G P.B)
    (a : D.active A r j) (T : Table V) :
    JointNumbers (jointDigits A q) (T.form (h.scene j a)) := by
  have hi : q ≤ jointDigits A q := by unfold jointDigits; omega
  refine ⟨⟨fun u v => (g.pos u v).mono hi,fun u v => (g.neg u v).mono hi,
    g.budget.mono hi⟩,?_,?_⟩
  · exact (h.radiusHeight a p).mono (by unfold jointDigits; omega)
  · exact (h.priceHeight j).mono (by unfold jointDigits; omega)

end Polylog.Fund.Sheet

namespace Polylog.Fund.Track
open Work Shared Anchor Sheet Shared.LP Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

include path in
theorem joint_input {q j : ℕ} (h : Units.InputHeight G q) (full : G.verts = univ)
    (budget : k ≤ Units.hi G) (live : u.data.active (chooseScale G.verts.card b) r j)
    (Y : Finset V) (order : List ↥((base u.ready j).form (u.ready.scene j live)).I)
    (T : ↥((base u.ready j).form (u.ready.scene j live)).I → Net V) :
    let A := chooseScale G.verts.card b
    let D := manyModel ((base u.ready j).form (u.ready.scene j live)) Y order T
    D.DenseHeight A.meshSize (Model.denseDigits (Fintype.card V) (Y.card*(order.length*Y.card))
      (matrixDigits (rowDigits (Fintype.card V) (jointDigits A (Units.endDigits G q)))
        (A.L*(A.ν+157)))) := by
  have g : Numbers (Units.endDigits G q) (Machine.plan G b k).G (Machine.plan G b k).B :=
    of_full_input h full budget
  have ok := u.ready.numbers path.fraction g live (base u.ready j)
  exact ok.dense_many Y order T u.ready.align.params.params.mesh_digits

end Polylog.Fund.Track
