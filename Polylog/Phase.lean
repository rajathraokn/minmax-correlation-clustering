import Polylog.CommonLevel

namespace Polylog.Fund.Sheet
open Shared Work Anchor Motion
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

def label := (D.raw A r j).labels (base h j) (h.scene j a) A.L
def atRaw := (D.raw A r j).response (base h j) (h.scene j a)
def atJoint := (selected h j).response (base h j) (h.scene j a)

attribute [local irreducible] Shared.LP.Model.run

theorem at_shift (k : ℕ) : atJoint h a k = atRaw h a (shift h a k) := by
  unfold atJoint selected
  rw [dite_eq_left a]
  rfl

theorem label_def (k : ℕ) :
    label h a k =
      stamp (allowance (Quota.threshold (base h j).K) (base h j).width A.L)
        (Quota.threshold (base h j).K) (atRaw h a k).clock ((D.raw A r j).Y k).card := rfl

theorem final_label :
    label h a (D.raw A r j).N =
    stamp (allowance ((D.frame A).b A j) (inner h a).z A.L)
      ((D.frame A).b A j) (inner h a).now (inner h a).size := by
  let n := finish h (j := j)
  have last : (D.raw A r j).Y (D.raw A r j).N = r.Y := (h.current j a).last
  have eq : atRaw h a (D.raw A r j).N = atJoint h a n := by
    rw [at_shift,show shift h a n = (D.raw A r j).N from shift_end h a]
  rw [label_def,eq,last]
  rfl

theorem shift_eq (k : ℕ) :
    shift h a k = recent (label h a) (D.raw A r j).N + k := by
  rfl

end Polylog.Fund.Sheet

namespace Polylog.Fund.Visit
open Shared Work Anchor Motion Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {L : EventLog V} {i j : ℕ} {r s : Request V} {u : Visit A P r} {v : Visit A P s}

structure Phase (u : Visit A P r) (v : Visit A P s) (L : EventLog V) (i j : ℕ)
    : Prop extends Level u v L i j where
  inside : (u.data.frame A).index A j (inner u.ready active) =
    (v.data.frame A).index A j (inner v.ready later)
  paths : Paths u.ready
  paths' : Paths v.ready
  yes : success u.ready active
  yes' : success v.ready later

namespace Phase
variable (h : Phase u v L i j)
include h

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem tags {k : ℕ} (le : k ≤ (u.data.raw A r j).N) :
    label v.ready h.later k = label u.ready h.active k := by
  have values : atRaw u.ready h.active k = atRaw v.ready h.later k := h.response le
  have Y : (v.data.raw A s j).Y k = (u.data.raw A r j).Y k := h.prior.sets _ le
  rw [label_def,label_def,values,h.common,Y]

theorem tag_end :
    label v.ready h.later (v.data.raw A s j).N =
    label u.ready h.active (u.data.raw A r j).N := by
  have w := inner_seen v.ready h.later h.paths' h.yes'
  have idx := h.inside
  have fr : u.data.frame A = v.data.frame A := congrArg (Route.frame A) h.route
  rw [← fr] at w idx
  rw [final_label,final_label,← fr]
  exact Frame.stamp_eq u.ready.align.params
    (inner_seen u.ready h.active h.paths h.yes) w rfl (congrArg Table.width h.common.symm) idx

theorem offset (k : ℕ) : shift v.ready h.later k = shift u.ready h.active k := by
  rw [shift_eq,shift_eq]
  exact congrArg (· + k) (recent_same _ _ h.prior.length (fun _ le => h.tags le) h.tag_end)

theorem span :
    Sheet.finish u.ready (j := j) ≤ Sheet.finish v.ready (j := j) ∧
    i + Sheet.finish v.ready (j := j) = L.length + Sheet.finish u.ready (j := j) := by
  have first := shift_end u.ready h.active
  have last := shift_end v.ready h.later
  rw [h.offset] at last
  have len := h.prior.length
  have same := h.prior.elapsed
  unfold shift at first last
  omega

theorem joint {k : ℕ} (le : k ≤ Sheet.finish u.ready (j := j)) :
    atJoint u.ready h.active k = atJoint v.ready h.later k := by
  rw [at_shift,at_shift,h.offset]
  exact h.response ((shift_mono u.ready h.active le).trans_eq (shift_end u.ready h.active))

end Phase
end Polylog.Fund.Visit
