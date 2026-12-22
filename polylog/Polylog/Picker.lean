import Polylog.Diagonal
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange

namespace Polylog.Anchor
open Finset Shared
variable {V : Type} [DecidableEq V]

/-- Every opponent is a vertex of the frozen domain. Keeping the
filtered list makes enumeration computable even for an empty family. -/
def opponents (F : Scene V) (c : V) :=
  (F.order.filter fun v => decide (v ∈ F.tests c)).dedup

theorem opponents_spec {F : Scene V} {G : Graph V} {B : ℚ}
    (p : F.Valid G B) (c : V) :
    (opponents F c).toFinset = F.tests c ∧
    (opponents F c).length ≤ F.Y.card := by
  have sub : F.tests c ⊆ F.Y₀ := by
    intro x hx
    exact (p.info (mem_filter.mp hx).1).1
  have eq : (opponents F c).toFinset = F.tests c := by
    ext x
    simp only [opponents,List.mem_toFinset,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨(p.ord x).mpr (sub hx),hx⟩⟩
  refine ⟨eq,?_⟩
  have nodup : (opponents F c).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup,eq]
  exact card_le_card (sub.trans p.grows)

namespace Series
variable (T : Series V)

abbrev Pick (V : Type) := ℕ × V × V
def candidates :=
  (List.range (T.m+1)).flatMap fun j =>
    T.order.flatMap fun x => T.order.map fun c => (j,x,c)

def check (Z : Finset V) (a : Pick V) :=
  let F := T.F a.1
  decide (T.active a.1 ∧ a.2.1 ∈ Z ∧
    (∀ u ∈ Z, F.h ≤ (ball F.Y F.d F.ρ u).card) ∧ a.2.2 ∈ F.anchors ∧
    avg (F.A a.2.2) (F.d a.2.1) ≤ 11*F.ρ ∧ (F.localSet a.2.2).card ≤ T.s a.1)

def select (Z : Finset V) := T.candidates.find? (T.check Z)

theorem check_iff (Z : Finset V) (j : ℕ) (x c : V) :
    T.check Z (j,x,c) = true ↔ T.Eligible Z j x c := by
  simp only [check,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.live,h.center,h.dense,h.anchor,h.near,h.count⟩⟩

theorem select_spec {T : Series V} {G : Graph V} {B : ℚ} {Z : Finset V}
    (h : T.Valid G B) (sub : Z ⊆ T.Y) (ne : Z.Nonempty) :
    ∃ j x c, T.select Z = some (j,x,c) ∧ T.Eligible Z j x c := by
  cases eq : T.select Z with
  | none =>
    obtain ⟨j,x,c,p⟩ := h.choose sub ne
    have hc := (h.scene j p.live).info p.anchor
    have cy := (h.scene j p.live).grows hc.1
    rw [h.set j p.live] at cy
    have mem : (j,x,c) ∈ T.candidates :=
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le p.live.1),
        List.mem_flatMap.mpr ⟨x,h.ord x (sub p.center),
          List.mem_map.mpr ⟨c,h.ord c cy,rfl⟩⟩⟩
    exact (List.find?_eq_none.mp eq _ mem ((T.check_iff Z j x c).mpr p)).elim
  | some p =>
    obtain ⟨j,x,c⟩ := p
    exact ⟨j,x,c,rfl,(T.check_iff Z j x c).mp (List.find?_some eq)⟩

end Series
end Polylog.Anchor
