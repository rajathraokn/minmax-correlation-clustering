import Polylog.FreezeAt

namespace Polylog.Fund.Tape
open Anchor Motion
variable {V : Type} [LinearOrder V] {t u : Tape V} {n m k : ℕ}

def observe (t : Tape V) (k K : ℕ) (z : ℚ) : Scene V :=
  observed (t.Y 0) (t.Y k) (t.Y 0).sort t.f k K z

theorem Prefix.observe (h : t.Prefix u n m) (le : k ≤ t.N) (K : ℕ) (z : ℚ) :
    u.observe k K z = t.observe k K z := by
  unfold Tape.observe observed
  rw [h.sets _ le,h.sets 0 (Nat.zero_le _),h.values _ le,h.values 0 (Nat.zero_le _)]
  rw [marked_same (fun _ hi => h.values _ (hi.trans le))]

end Polylog.Fund.Tape
namespace Polylog.Fund.Sheet
open Shared Work Anchor Motion
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

def pastScene (k : ℕ) :=
  (D.view A r j).observe (shift h a k) (base h j).K (widthAt r j)

def pastTable (k : ℕ) := ((interval h a).table.truncate k)

def snapshot (T : Table V) (M : ℕ → Samples.Answer V) (k : ℕ) : Table V :=
  { T with N := k, t₀ := (M 0).shared, t := (M 0).shared, path := fun i => (M (min i k)).x }

attribute [local irreducible] Shared.LP.Model.run

theorem snapshot_eq (k : ℕ) :
    pastTable h a k = snapshot (base h j) (atJoint h a) k := rfl

omit [LinearOrder V] [Fintype V] in
theorem snapshot_congr {T T' : Table V} {M M' : ℕ → Samples.Answer V} {k : ℕ}
    (eq : T = T') (agree : ∀ i ≤ k, M i = M' i) :
    snapshot T M k = snapshot T' M' k := by
  have path : (fun i => (M (min i k)).x) = fun i => (M' (min i k)).x :=
    funext fun _ => congrArg Samples.Answer.x (agree _ (min_le_right ..))
  unfold snapshot
  rw [eq,path,agree 0 (Nat.zero_le _)]

theorem past_bad (k : ℕ) :
    (pastTable h a k).exceptions (pastScene h a k) = (interval h a).bad (shift h a k) k :=
  (interval h a).table.trunc_flags (pastScene h a k) k

theorem past_window (x : Window h j) (k : ℕ) :
    x.sets a k = (pastTable h a k).padAt (pastScene h a k) (x.pair a).val x.index ∪
      (pastTable h a k).exceptions (pastScene h a k) := by
  rw [past_bad]
  exact congrArg (fun z => z ∪ (interval h a).bad (shift h a k) k)
    (((interval h a).table.trunc_pad (pastScene h a k) k x.center x.coord).symm)

end Polylog.Fund.Sheet

namespace Polylog.Fund.Visit.Phase
open Shared Work Anchor Motion Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {L : EventLog V} {i j : ℕ} {r s : Request V} {u : Visit A P r} {v : Visit A P s}
    (h : Phase u v L i j) {k : ℕ} (le : k ≤ Sheet.finish u.ready (j := j))
include h
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

include le in
theorem bound : shift u.ready h.active k ≤ (u.data.view A r j).N :=
  (shift_mono u.ready h.active le).trans_eq (shift_end u.ready h.active)

include le in
theorem same_scene : pastScene v.ready h.later k = pastScene u.ready h.active k := by
  have rad : widthAt s j = widthAt r j := by rw [widthAt,widthAt,h.width]
  unfold pastScene
  rw [h.offset,rad,h.common]
  exact h.prior.observe (h.bound le) _ _

include le in
theorem same_table : pastTable v.ready h.later k = pastTable u.ready h.active k := by
  rw [snapshot_eq,snapshot_eq]
  exact snapshot_congr h.common.symm (fun _ lt => (h.joint (lt.trans le)).symm)

include le in
theorem same_bad :
    (interval v.ready h.later).bad (shift v.ready h.later k) k =
      (interval u.ready h.active).bad (shift u.ready h.active k) k := by
  rw [← past_bad,← past_bad,h.same_scene le,h.same_table le]

theorem old_history :
    (oldTape u.ready h.active).Prefix (oldTape v.ready h.later) i L.length := by
  refine ⟨⟨h.span.1,?_,?_,?_⟩,h.span.2⟩
  · intro l hl
    change oldSets v.ready h.later l = oldSets u.ready h.active l
    unfold oldSets IntervalData.old
    rw [h.same_bad hl,h.offset]
    exact congrArg (fun Z => (interval u.ready h.active).bad (shift u.ready h.active l) l ∩ Z)
      (h.prior.sets _ (h.bound hl))
  · intro l hl
    change (v.data.view A s j).f (shift v.ready h.later l) =
      (u.data.view A r j).f (shift u.ready h.active l)
    rw [h.offset]
    exact h.prior.values _ (h.bound hl)
  · intro l hl
    change (v.data.view A s j).clock (shift v.ready h.later l) =
      (u.data.view A r j).clock (shift u.ready h.active l)
    rw [h.offset]
    exact h.prior.clocks _ (h.bound hl)

theorem old_radius : (oldNeed u.ready h.active).τ = (oldNeed v.ready h.later).τ :=
  by
    have eq := congrArg (fun F : Scene V => F.radius/65536) h.scene
    exact eq

variable (x : Window u.ready j) (y : Window v.ready j)

theorem window_history
    (pair : (x.pair h.active).val = (y.pair h.later).val) (slot : x.index = y.index) :
    (x.tape h.active).Prefix (y.tape h.later) i L.length := by
  refine ⟨⟨h.span.1,?_,?_,?_⟩,h.span.2⟩
  · intro l hl
    change y.sets h.later l = x.sets h.active l
    rw [past_window,past_window,h.same_scene hl,h.same_table hl,pair,slot]
  · intro l hl
    funext p
    change (atJoint v.ready h.later l).x (p.1,(y.pair h.later).val,p.2) =
      (atJoint u.ready h.active l).x (p.1,(x.pair h.active).val,p.2)
    rw [h.joint hl,pair]
  · intro l hl
    exact congrArg Samples.Answer.clock (h.joint hl).symm

theorem window_radius : (x.need h.active).τ = (y.need h.later).τ :=
  by
    have eq := congrArg (fun T : Table V => T.width/4) h.common
    exact eq

end Polylog.Fund.Visit.Phase
