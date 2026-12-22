import Polylog.Joint

/-! A selected anchor determines all opponent indices, coordinates,
padded domains and flags. No pivot assignment function is supplied. -/
namespace Polylog.Anchor.Table
open Finset Shared
variable {V : Type} [DecidableEq V] (A : Table V) (F : Scene V) (x c : V)

abbrev Index := Fin (opponents F c).length
def pair (i : Index F c) := (c,(opponents F c).get i)

def family (old : V → V) : Scene.Family (V := V) (Index F c) where
  center := x
  c := c
  opponent := (opponents F c).get
  e₀ i := A.metric 0 (pair F c i)
  e i := A.metric A.N (pair F c i)
  t₀ := A.t₀
  t := A.t
  exc u := decide (u ∈ A.exceptions F)
  old := old

def values (i : Index F c) (u : V) := avg (F.A c) (A.metric A.N (pair F c i) u)

def bank : Padded.Bank V (Index F c) where
  pts := if (F.localSet c).card ≤ A.s then F.localSet c else ∅
  y₀ i u := avg (F.A c) (A.metric 0 (pair F c i) u)
  P := A.slots
  s := A.s
  H := A.H
  width := A.width
  pos := A.pos
  fit := A.fit
  bound := by split <;> simp_all

variable {A F x c} {Z : Finset V} {G : Graph V} {B : ℚ} (p : A.Valid F G B)
    {old : V → V}
include p

theorem Valid.snapshot (reg : (F.localSet c).card ≤ A.s) :
    Scene.Family.Snapshot F (A.family F x c old) (A.bank F c) Z (A.exceptions F) := by
  refine ⟨by simp [bank,reg,family],fun _ _ => rfl,fun u _ hu => ?_,p.capacity.2⟩
  simp [family,hu]

set_option maxHeartbeats 900000 in
theorem Valid.prepare (sub : Z ⊆ F.Y) (dense : ∀ u ∈ Z, F.dense u)
    (center : x ∈ Z) (hc : c ∈ F.anchors) (near : avg (F.A c) (F.d x) ≤ 11*F.ρ)
    (reg : (F.localSet c).card ≤ A.s)
    (answer : ∀ u ∈ Z, u ∈ A.exceptions F →
      old u ∈ F.Y ∧ F.d u (old u) ≤ F.radius/65536) :
    (A.family F x c old).Prepared F Z ((A.bank F c).windows (A.values F c)) G B := by
  have eq := (opponents_spec p.old c).1
  have opp (i : Index F c) : (opponents F c).get i ∈ F.tests c := by
    rw [← eq]
    exact List.mem_toFinset.mpr (List.get_mem ..)
  have both (i : Index F c) : pair F c i ∈ A.pairs F :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hc,(mem_filter.mp (opp i)).1⟩,reg,opp i⟩
  have good (u) (no : (A.family F x c old).exc u = false) : u ∉ A.exceptions F :=
    of_decide_eq_false no
  refine ⟨p.old,p.moved,sub,dense,center,hc,near,opp,?_,
    fun i => p.test _ (both i),fun i => p.sep _ (both i),
    fun i => p.base _ (both i),fun i => p.link _ (both i),
    fun u _ no he => good u no (mem_union_left _ (mem_union_left _ he)),
    fun u _ no he => good u no (mem_union_left _ (mem_union_right _ he)),
    fun u hu no i => p.stable (sub hu) (good u no) (both i),
    fun u hu yes => answer _ hu (of_decide_eq_true yes),
    fun _ _ => rfl,(A.bank F c).layout (A.values F c),p.width⟩
  intro k hk
  change k ∈ F.tests c at hk
  rw [← eq] at hk
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hk)
  exact ⟨i,hi⟩

end Polylog.Anchor.Table


