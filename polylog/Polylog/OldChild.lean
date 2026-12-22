import Polylog.Timeline
import Polylog.Notebook

namespace Polylog.Anchor.IntervalData
variable {V : Type} [DecidableEq V] (I : IntervalData V)

theorem packedEnd (k : ℕ) :
    I.packed k I.table.N = I.table.compact (I.frame k) := rfl

end Polylog.Anchor.IntervalData
namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)
attribute [local irreducible] Shared.LP.Model.run

theorem packed_eq :
    (interval h a).packed (D.view A r j).N (finish h (j := j)) = full h a :=
  (interval h a).packedEnd _

theorem frame_eq :
    (interval h a).frame (D.view A r j).N = (D.schedule A r).scene r j := rfl

end Polylog.Fund.Sheet

namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

def oldSets (i : ℕ) := (interval h a).old (shift h a i) i
def oldTape := Tape.restrict (oldSets h a) (D.view A r j) (shift h a) (finish h (j := j))

def oldNeed : Request V :=
  ⟨(base h j).K,r.m-(j+1),(full h a).exceptions ((D.schedule A r).scene r j) ∩ r.Y,
    r.d,((D.schedule A r).scene r j).radius/65536⟩

theorem oldSets_grow {i k : ℕ} (le : i ≤ k) (endTime : k ≤ finish h (j := j)) :
    oldSets h a i ⊆ oldSets h a k :=
  IntervalData.old_grow (I := interval h a) (shift_growth h a le endTime)
    (shift_mono h a le) le

theorem oldTape_last : (oldTape h a).Y (oldTape h a).N = (oldNeed h a).Y := by
  let t := D.view A r j
  let I := interval h a
  let n := finish h (j := j)
  have eq : shift h a n = t.N := shift_end h a
  have last : I.Y t.N = r.Y := (h.current j a).last
  change I.old (shift h a n) n = (full h a).exceptions ((D.schedule A r).scene r j) ∩ r.Y
  rw [← packed_eq h a,← frame_eq h a,eq]
  change I.old t.N n = (I.packed t.N n).exceptions (I.frame t.N) ∩ r.Y
  rw [I.compact_bad,IntervalData.old,last]

theorem oldTape_point :
    (fun u v => (oldTape h a).f (oldTape h a).N (u,v)) = (oldNeed h a).d := by
  change (fun u v => (D.view A r j).f (shift h a (finish h (j := j))) (u,v)) = r.d
  rw [shift_end]
  exact (h.current j a).point

omit [Fintype V] in
include h a in
theorem view_certified : (D.view A r j).Certified A P (D.frame A) := by
  have start := D.tape.start_le ((D.frame A).b A j) (widthAt r j) A.L
  have mono := h.feed.trace.mono 0 _ (Nat.zero_le _) start
  refine ⟨(h.current j a).feed,h.precision,?_⟩
  let b := (D.frame A).b A j
  let z := widthAt r j
  change D.tape.clock (D.tape.start b z A.L + (D.tape.epoch b z A.L).N) -
    D.tape.clock (D.tape.start b z A.L) ≤ _
  rw [D.tape.endTime]
  exact (sub_le_sub (le_refl _) mono).trans h.span

theorem oldTape_certified :
    (oldTape h a).Certified A P ((D.frame A).old A j) :=
  (view_certified h a).old j (shift_mono h a) (shift_end h a).le
    (fun _ _ le hi => oldSets_grow h a le hi) (fun _ _ => inter_subset_right)

theorem oldNeed_size (paths : Paths h) (yes : success h a) :
    (oldNeed h a).Y.card ≤ (oldNeed h a).k := by
  have cap := (full_valid h a paths yes).capacity.1
  apply (card_le_card inter_subset_left).trans
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans cap

theorem oldNeed_pos (ns : ¬ (oldNeed h a).small) (paths : Paths h) (yes : success h a) :
    0 < (D.frame A).s A (j+1) := by
  have ne : (oldNeed h a).Y.Nonempty := by
    by_contra e
    apply ns
    exact fun u hu => (e ⟨u,hu⟩).elim
  exact (card_pos.mpr ne).trans_le (oldNeed_size h a paths yes)

end Polylog.Fund.Sheet

/-! Any nonterminal old child can be read directly from the parent.
It keeps the parent's supplier forest. -/
namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)
    (nets : ℕ → ℕ → V × V → Net V)

def oldSheet : Sheet V := ⟨oldDigit h a :: D.route,oldTape h a,nets⟩

theorem old_inside : (oldNeed h a).Y ⊆ r.Y := inter_subset_right

theorem old_ready (paths : Paths h) (yes : success h a) (ns : ¬ (oldNeed h a).small) :
    (oldSheet h a nets).Ready A (oldNeed h a) P := by
  have pos := oldNeed_pos h a ns paths yes
  have cert := oldTape_certified h a
  have m : (D.frame A).m = r.m := h.align.rem
  have v : (D.frame A).Valid A := h.align.params
  obtain ⟨lt,valid,cap⟩ := v.next (a.1.trans_eq m.symm) pos
  have rad : 0 < ((D.schedule A r).scene r j).radius := by
    have := (h.scene j a).pos
    unfold Scene.radius
    positivity
  refine ⟨old_legal h a paths yes pos,?_,cert.feed,oldTape_last h a,oldTape_point h a,
    cert.precise,cert.span⟩
  refine ⟨valid,h.align.levels,h.align.depth,cap,?_,?_,?_,
    (old_inside h a).trans h.align.vertices,oldNeed_size h a paths yes,h.align.globalSize⟩
  · exact congrArg (fun i => i-(j+1)) m
  · exact div_pos rad (by norm_num)
  · exact h.align.scaled.old (lt.trans_eq m) le_rfl ((D.schedule A r).radius r j) rad.le

end Polylog.Fund.Sheet

namespace Polylog.Fund.Visit
open Shared Work Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V} {r : Request V}
    (u : Visit A P r) {j : ℕ} (a : u.data.active A r j) (nets : ℕ → ℕ → V × V → Net V)
    (paths : Paths u.ready) (yes : success u.ready a) (ns : ¬ (oldNeed u.ready a).small)

def oldChild : Visit A P (oldNeed u.ready a) :=
  ⟨oldSheet u.ready a nets,old_ready u.ready a nets paths yes ns,u.domain,u.tree⟩

theorem old_local {L : Shelf V} (v : u.Local L)
    (chain : Paths (u.oldChild a nets paths yes ns).ready)
    (link : L.Follows (u.oldChild a nets paths yes ns)) :
    (u.oldChild a nets paths yes ns).Local L :=
  ⟨chain,(old_inside u.ready a).trans v.grow,v.legal,v.current,link⟩

end Polylog.Fund.Visit
