import Polylog.Recover

/-! Executable LP generation from the retained forests. Only the
query enumeration and input data are needed. -/
namespace Polylog.Shared.LP
open Finset Form
variable {V J : Type} (G : Graph V) (B : ℚ)

theorem layout_net (Y : Finset V) (T : Net V) :
    Layout G B (T.model G B Y) (T.emit Y 0 1) := by
  intro m x
  constructor
  · intro h
    let z : Memory V := fun _ => ⟨m,x⟩
    obtain ⟨w,init,ok⟩ := Net.complete (z := z) (i := 0) (start := 1) (by decide) h
    exact ⟨w,init 0 (by decide),ok⟩
  · rintro ⟨z,head,ok⟩
    have valid := Net.sound ok
    rw [head] at valid
    exact valid

variable [LinearOrder V] [Fintype V]

section RootInput
variable [DecidableRel G.hard] (T : Net V)

def mainModel : Model V (V × V) where
  rows := root G B ++ encode G B (T.emit G.verts 0 1)
  coord p := Aff.entry 0 p.1 p.2
  order := G.verts.sort.product G.verts.sort

theorem main_active : (mainModel G B T).active = G.verts ×ˢ G.verts := by
  ext p
  obtain ⟨u,v⟩ := p
  simp [Model.active,mainModel]

theorem main_exact :
    let D := mainModel G B T
    Projects D.active {x | Root G B (T.model G B G.verts) (fun u v => x (u,v))}
      D.rows D.value := by
  intro D
  have shape := layout_net G B G.verts T
  have val (z : Memory V) (u v) : D.value z (u,v) = (z 0).x u v := by
    simp [D,mainModel,Model.value]
  constructor
  · intro z hz
    obtain ⟨top,rest⟩ := (sat_append ..).mp hz
    obtain ⟨one,pay,hard⟩ := (root_iff ..).mp top
    have good : Root G B (T.model G B G.verts) (z 0).x :=
      ⟨(shape ..).mpr ⟨z,by rw [← one],(encode_iff ..).mp rest⟩,pay,hard⟩
    change Root G B _ (fun u v => D.value z (u,v))
    simp only [val]
    exact good
  · intro y hy a _
    exact (Net.head hy.1).2.1 a.1 a.2
  · intro y hy
    obtain ⟨z,eq,model⟩ := (shape _ _).mp hy.1
    refine ⟨z,(sat_append ..).mpr ⟨(root_iff ..).mpr ?_,(encode_iff ..).mpr model⟩,?_⟩
    · rw [eq]
      exact ⟨rfl,hy.2⟩
    · rintro ⟨u,v⟩ _
      rw [val,eq]

end RootInput

variable [DecidableEq J] (A : Form V J) (Y : Finset V)
    (order : List ↥A.I) (T : ↥A.I → Net V)
def manyModel : Model V (V × J × V) where
  rows := joint A Y order (fun i => (T i).emit Y 0 1)
  coord p := if h : p.2.1 ∈ A.I then
    Aff.entry (slot (order.idxOf ⟨_,h⟩) 0) p.1 p.2.2 else Aff.lit 0
  order := Y.sort.product ((order.map Subtype.val).product Y.sort)

variable (all : ∀ i, i ∈ order)
include all

theorem many_active : (manyModel A Y order T).active = Y ×ˢ (A.I ×ˢ Y) := by
  have eq (j : J) : j ∈ order.map Subtype.val ↔ j ∈ A.I := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact i.property
    · intro h
      exact List.mem_map.mpr ⟨⟨j,h⟩,all _,rfl⟩
  ext p
  obtain ⟨u,i,v⟩ := p
  simp only [Model.active,manyModel,List.mem_toFinset,mem_product]
  change (u,i,v) ∈ Y.sort ×ˢ ((order.map Subtype.val) ×ˢ Y.sort) ↔ _
  rw [List.mem_product,List.mem_product,eq,mem_sort,mem_sort]

theorem many_exact (nn : 0 ≤ A.E)
    (ok : ∀ i, Built A.G A.B Y ((T i).model A.G A.B Y) (T i).size) :
    let D := manyModel A Y order T
    Projects D.active (A.space Y (fun i => (T i).model A.G A.B Y)) D.rows D.value := by
  have value : (manyModel A Y order T).value = jointView A order := by
    funext z p
    by_cases h : p.2.1 ∈ A.I <;> simp [Model.value,manyModel,jointView,h]
  dsimp only
  rw [value,many_active A Y order T all]
  exact joint_project A Y order all (fun i => layout_net A.G A.B Y (T i)) nn ok

end Polylog.Shared.LP



