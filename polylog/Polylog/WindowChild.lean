import Polylog.OldChild

namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

structure Window (h : D.Ready A r P) (j : ℕ) where
  center : V
  opponent : Table.Index ((D.schedule A r).scene r j) center
  index : ℕ
  enrolled : center ∈ ((D.schedule A r).scene r j).anchors
  size : (((D.schedule A r).scene r j).localSet center).card ≤ (base h j).s
  slot : index < ((base h j).bank ((D.schedule A r).scene r j) center).count

namespace Window
variable {h} (x : Window h j)

def coord := (x.opponent,x.index)

def pair : Pair h (j := j) := by
  let F := (D.schedule A r).scene r j
  have opp : (opponents F x.center).get x.opponent ∈ F.tests x.center := by
    rw [← (opponents_spec (h.scene j a) x.center).1]
    exact List.mem_toFinset.mpr (List.get_mem ..)
  exact ⟨Table.pair F x.center x.opponent,mem_filter.mpr
    ⟨mem_product.mpr ⟨x.enrolled,(mem_filter.mp opp).1⟩,x.size,opp⟩⟩

def sets (i : ℕ) := (interval h a).window (shift h a i) i x.center x.coord

def tape := Tape.projected (solved h a) (x.pair a).val (x.sets a) id (finish h (j := j))

def need : Request V :=
  let T := full h a
  let F := (D.schedule A r).scene r j
  let B := T.bank F x.center
  ⟨B.s/B.H,P.J,B.domain (T.exceptions F) x.coord,T.metric T.N (x.pair a).val,B.width/4⟩

theorem grow {i k : ℕ} (le : i ≤ k) (endTime : k ≤ finish h (j := j)) :
    x.sets a i ⊆ x.sets a k :=
  IntervalData.window_grow (I := interval h a) (shift_growth h a le endTime)
    (shift_mono h a le) le x.center x.coord

theorem sub {i : ℕ} (hi : i ≤ finish h (j := j)) :
    x.sets a i ⊆ (solved h a).Y i := by
  rw [shift_domain]
  exact (interval h a).window_sub (shift_inside h a hi) i x.center x.coord

theorem last : (x.tape a).Y (x.tape a).N = (x.need a).Y := by
  let I := interval h a
  let n := finish h (j := j)
  let t := D.view A r j
  have eq : shift h a n = t.N := shift_end h a
  change I.window (shift h a n) n x.center x.coord =
    ((full h a).bank ((D.schedule A r).scene r j) x.center).domain
      ((full h a).exceptions ((D.schedule A r).scene r j)) x.coord
  rw [eq,← packed_eq h a]
  exact (I.compact_window t.N n x.center x.coord).symm

theorem point : (fun u v => (x.tape a).f (x.tape a).N (u,v)) = (x.need a).d := by
  let q := (x.pair a).val
  let T := (selected h j).freeze (base h j) (h.scene j a)
  have last : (full h a).metric (full h a).N = T.metric T.N :=
    T.same_last ((D.schedule A r).scene r j)
  change Form.atPair ((solved h a).x (finish h (j := j))) q =
    (full h a).metric (full h a).N q
  rw [last]
  rfl

theorem inside (paths : Paths h) : (x.need a).Y ⊆ r.Y := by
  have eq : (solved h a).Y (finish h (j := j)) = r.Y :=
    (h.sound paths j a).last.symm.trans (h.current j a).last
  rw [← x.last a,← eq]
  exact x.sub a le_rfl

theorem fits (paths : Paths h) (yes : success h a) :
    A.H * (x.need a).Y.card ≤ (D.frame A).s A j := by
  let F := (D.schedule A r).scene r j
  let T := full h a
  exact (T.bank F x.center).capacity (a := x.coord) x.slot _ (full_valid h a paths yes).capacity.2

theorem big (paths : Paths h) (yes : success h a) (ns : ¬ (x.need a).small) :
    A.H ≤ (D.frame A).s A j := by
  have ne : (x.need a).Y.Nonempty := by
    by_contra e
    apply ns
    exact fun u hu => (e ⟨u,hu⟩).elim
  exact (Nat.le_mul_of_pos_right _ (card_pos.mpr ne)).trans (x.fits a paths yes)

theorem certified (paths : Paths h) (yes : success h a) (ns : ¬ (x.need a).small) :
    (x.tape a).Certified A P ((D.frame A).window A j) :=
  projected h a paths yes (x.pair a) (x.big a paths yes ns) monotone_id le_rfl
    (fun _ _ le hi => x.grow a le hi) (fun _ hi => x.sub a hi)

end Window
end Polylog.Fund.Sheet

/-! A window selects its own supplying query from the joint LP.
The exact last net for this query is the forest to repair. -/
namespace Polylog.Fund.Sheet.Window
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} {h : D.Ready A r P} {j : ℕ} (a : D.active A r j)
    (x : Window h j)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

def digit := windowDigit h a (x.pair a) x.index
def tree := (selected h j).forest (finish h (j := j)) (x.pair a).val

omit [Fintype V] in
theorem slot_lt : x.index < A.P := by
  have b : x.index < A.P - 8*A.H := x.slot
  exact b.trans_le (Nat.sub_le ..)

theorem frame_eq :
    Route.frame A (x.digit a :: D.route) = (D.frame A).window A j := by
  rw [Route.frame,Route.step,ite_eq_right (show (x.digit a).branch ≠ 0 by
    simp [digit,windowDigit,Digit.window])]
  rfl

variable (paths : Paths h) (yes : success h a)
include paths yes

theorem supplied :
    Net.Legal P.G P.B r.Y (x.tree a) ∧ (x.tree a).model P.G P.B r.Y 1 (x.need a).d := by
  let U := solved h a
  let i := x.pair a
  have v := solved_valid h a paths yes
  have last : r.Y = U.Y U.N := (h.current j a).last.symm.trans (h.sound paths j a).last
  have point : (x.need a).d = Form.atPair (U.x U.N) i.val := (x.point a).symm
  rw [last,point]
  obtain ⟨_,meets⟩ := (v.opt _ le_rfl).mem
  exact ⟨v.built _ le_rfl i,meets.kept i⟩

variable (ns : ¬ (x.need a).small) (nets : ℕ → ℕ → V × V → Net V)

def child : Sheet V := ⟨x.digit a :: D.route,x.tape a,nets⟩

include ns
theorem ready : (x.child a nets).Ready A (x.need a) P := by
  have cap := x.big a paths yes ns
  have cert := x.certified a paths yes ns
  have v : (D.frame A).Valid A := h.align.params
  obtain ⟨fresh,_,eq⟩ := v.fresh cap
  have pos : 0 < A.H := by have := v.params.two; omega
  have key : ((x.child a nets).schedule A (x.need a)).frame = (D.frame A).window A j :=
    x.frame_eq a
  have matchSize : ((D.frame A).window A j).k = (x.need a).k := by
    change _ = (D.frame A).s A j / A.H
    rw [← eq,Nat.mul_div_cancel_left _ pos]
  have span : (x.tape a).clock (x.tape a).N - (x.tape a).clock 0 ≤
      2*(((x.child a nets).frame A).M A:ℚ)^2 := by
    change _ ≤ 2*((Route.frame A (x.digit a :: D.route)).M A:ℚ)^2
    rw [x.frame_eq a]
    exact cert.span
  refine ⟨window_legal h a paths yes cap (x.pair a) x.slot_lt,?_,cert.feed,
    x.last a,x.point a,cert.precise,span⟩
  refine ⟨?_,h.align.levels,h.align.depth,?_,?_,div_pos (base h j).pos (by norm_num),
    P.window_scale (h.price j),(x.inside a paths).trans h.align.vertices,?_,h.align.globalSize⟩
  · rw [key]
    exact fresh
  · rw [key]
    exact matchSize
  · rw [key]
    exact h.align.depth
  · change _ ≤ (D.frame A).s A j / A.H
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    exact x.fits a paths yes

def childVisit : Visit A P (x.need a) :=
  ⟨x.child a nets,x.ready a paths yes ns nets,r.Y,x.tree a⟩

theorem child_local {L : Shelf V} (chain : Paths (x.childVisit a paths yes ns nets).ready)
    (link : L.Follows (x.childVisit a paths yes ns nets)) :
    (x.childVisit a paths yes ns nets).Local L :=
  ⟨chain,x.inside a paths,(x.supplied a paths yes).1,(x.supplied a paths yes).2,link⟩

end Polylog.Fund.Sheet.Window
