import Polylog.Component
import Polylog.MatrixLP

/-! Assemble the retained systems, distinguished means, shared
epigraph and masked excesses into one LP. No ordering of the query
type is required, only a finite exhaustive list. -/
namespace Polylog.Shared.LP
open Finset Form
variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (A : Form V J) (Y : Finset V) (order : List ↥A.I)
    (L : ↥A.I → List (Clause V))

def joint : Rows V :=
  header A Y ++ bundle order (fun i => part A i (order.idxOf i) (L i))

def jointView (z : Memory V) : Form.Vector V J := fun p =>
  if h : p.2.1 ∈ A.I then
    (z (slot (order.idxOf ⟨_,h⟩) 0)).x p.1 p.2.2
  else 0

omit [LinearOrder V] [Fintype V] in
theorem view_pair (z : Memory V) (i : ↥A.I) :
    atPair (jointView A order z) i.val = (z (slot (order.idxOf i) 0)).x := by
  funext u v
  simp only [atPair,jointView,dite_eq_left i.property]

variable {L} {K : ↥A.I → System V} {n : ↥A.I → ℕ}
    (all : ∀ i, i ∈ order) (layout : ∀ i, Layout A.G A.B (K i) (L i))
include all layout

theorem joint_lift (x : Form.Vector V J) (hx : x ∈ A.space Y K) :
    ∃ z, sat z (joint A Y order L) ∧
      ∀ a ∈ Y ×ˢ (A.I ×ˢ Y), jointView A order z a = x a := by
  obtain ⟨t,h⟩ := hx
  choose w hw using fun i => (layout i 1 _).mp (h.kept i)
  obtain ⟨z,hz,he,hq⟩ := assemble (rank_inj all) (⟨1,t⟩ : Block V)
    ⟨1,excesses A t⟩ w
  have eq (i : ↥A.I) : z (slot (order.idxOf i) 0) = ⟨1,atPair x i.val⟩ :=
    (congrFun (hq i) 0).trans (hw i).1
  refine ⟨z,(sat_append ..).mpr ⟨header_write A Y
    ⟨h.budget.2.1,h.budget.2.2.2.2.2,h.trial⟩ (congrArg Block.x hz) (congrArg Block.x he),
      (sat_bundle z all _).mpr ?_⟩,?_⟩
  · intro i
    rw [part_iff,hq i,eq i,hz]
    exact ⟨(hw i).2,rfl,h.sep i,h.link _ i.property⟩
  · rintro ⟨a,i,v⟩ mem
    have hi := (mem_product.mp (mem_product.mp mem).2).1
    simp only [jointView,dite_eq_left hi,eq,atPair]

theorem joint_project (nn : 0 ≤ A.E) (built : ∀ i, Built A.G A.B Y (K i) (n i)) :
    Projects (Y ×ˢ (A.I ×ˢ Y)) (A.space Y K) (joint A Y order L) (jointView A order) := by
  refine ⟨?_,?_,joint_lift A Y order all layout⟩
  · intro z hz
    obtain ⟨top,parts⟩ := (sat_append ..).mp hz
    have ok := header_read A Y top
    let x := jointView A order z
    have facts (i : ↥A.I) : K i 1 (atPair x i.val) ∧
        (A.Q i).distinguished 1 (atPair x i.val) ∧
        ∀ u v, 128*A.E*atPair x i.val u v ≤ (z 0).x u v := by
      unfold x
      rw [view_pair]
      exact part_read A (layout i) ((sat_bundle z all _).mp parts i)
    have basic (i) (hi : i ∈ A.I) : Basic A.G A.B Y 1 (atPair x i) :=
      (built ⟨i,hi⟩).basic (facts ⟨i,hi⟩).1
    obtain ⟨budget,trial⟩ := envelope_from_slack (a := 128*A.E) (by positivity)
      basic ok.box ok.pay ok.trial (fun i hi => (facts ⟨i,hi⟩).2.2)
    exact ⟨_,budget,trial,fun i => (facts i).1,fun i => (facts i).2.1,
      fun i hi => envelope_ge _ _ _ hi⟩
  · rintro y ⟨t,h⟩ ⟨u,i,v⟩ mem
    have hi := (mem_product.mp (mem_product.mp mem).2).1
    exact ((built ⟨i,hi⟩).basic (h.kept _)).2.1 u v

omit layout in
theorem joint_compile (nn : 0 ≤ A.E) (built : ∀ i, Built A.G A.B Y (K i) (n i)) :
    ∃ W : ↥A.I → List (Clause V), (∀ i, (W i).length = 2*n i+1) ∧
      Projects (Y ×ˢ (A.I ×ˢ Y)) (A.space Y K) (joint A Y order W) (jointView A order) := by
  choose W size bound model using fun i => Net.flatten (built i)
  exact ⟨W,size,joint_project A Y order all model nn built⟩

end Polylog.Shared.LP
