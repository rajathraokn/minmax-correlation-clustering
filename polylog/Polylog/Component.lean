import Polylog.MaskRows

/-! A projection has to lift a point exactly on the active coordinates.
Coordinates outside the objective can vary, provided the decoded point
belongs to the feasible region. -/
namespace Polylog.Shared.LP
open Finset Aff
variable {V J I : Type}

structure Projects (S : Finset I) (K : Set (I → ℚ)) (L : Rows V)
    (view : Memory V → I → ℚ) : Prop where
  read : ∀ z, sat z L → view z ∈ K
  box : ∀ y ∈ K, Grid.Box S y
  lift : ∀ y ∈ K, ∃ z, sat z L ∧ ∀ a ∈ S, view z a = y a

theorem Projects.nonempty {S : Finset I} {K : Set (I → ℚ)} {L : Rows V}
    {view : Memory V → I → ℚ} (p : Projects S K L view) :
    K.Nonempty ↔ ∃ z, sat z L := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := p.lift y hy
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,p.read z hz⟩

def Layout (G : Graph V) (B : ℚ) (K : System V) (L : List (Clause V)) :=
  ∀ m x, K m x ↔ ∃ z : Memory V, z 0 = ⟨m,x⟩ ∧ Clause.holds G B z L

variable (A : Form V J) [LinearOrder V] [Fintype V]

def part (i : ↥A.I) (k : ℕ) (L : List (Clause V)) : Rows V :=
  let j := slot k 0
  move (slot k) (encode A.G A.B L) ++
  eqRow (Aff.mass j) (lit 1) ++
  leRow (lit (9/10)) (average j (A.Q i).A (A.Q i).D) ++
  leRow (inside j (A.Q i)) (lit (1/100)) ++
  (each univ fun u => each univ fun v =>
    leRow (times (128*A.E) (entry j u v)) (entry 0 u v))

theorem part_iff (i : ↥A.I) (k : ℕ) (L : List (Clause V)) (z : Memory V) :
    sat z (part A i k L) ↔
      Clause.holds A.G A.B (z ∘ slot k) L ∧ (z (slot k 0)).m = 1 ∧
      (A.Q i).distinguished 1 (z (slot k 0)).x ∧
      ∀ u v, 128*A.E*(z (slot k 0)).x u v ≤ (z 0).x u v := by
  simp only [part,sat_append,sat_move,encode_iff,sat_eq,sat_le,
    eval_mass,eval_lit,eval_average,inside,eval_add,sat_each,mem_univ,true_implies,
    eval_entry,eval_times,Query.distinguished,mul_one,and_assoc]

theorem part_read {i : ↥A.I} {k : ℕ} {L : List (Clause V)} {z : Memory V} {K : System V}
    (model : Layout A.G A.B K L) (h : sat z (part A i k L)) :
    K 1 (z (slot k 0)).x ∧ (A.Q i).distinguished 1 (z (slot k 0)).x ∧
      ∀ u v, 128*A.E*(z (slot k 0)).x u v ≤ (z 0).x u v := by
  obtain ⟨mem,eq,rest⟩ := (part_iff ..).mp h
  exact ⟨(model ..).mpr ⟨_,by rw [← eq]; rfl,mem⟩,rest⟩

variable (G : Graph V) (B : ℚ) [DecidableRel G.hard]
def rootView (z : Memory V) (p : V × V) := (z 0).x p.1 p.2

theorem root_project {K : System V} {n : ℕ} (h : Built G B G.verts K n) :
    ∃ L : List (Clause V), L.length = 2*n+1 ∧
    Projects (G.verts ×ˢ G.verts) {x | Root G B K (fun u v => x (u,v))}
      (root G B ++ encode G B L) rootView := by
  obtain ⟨L,sz,_,cert⟩ := root_compile G B h
  refine ⟨L,sz,?_,?_,?_⟩
  · intro z hz
    exact (cert _).mpr ⟨z,rfl,hz⟩
  · intro y hy a _
    exact (h.basic hy.1).2.1 a.1 a.2
  · intro y hy
    obtain ⟨z,e,hz⟩ := (cert _).mp hy
    exact ⟨z,hz,fun a _ => by rw [rootView,e]⟩

end Polylog.Shared.LP
