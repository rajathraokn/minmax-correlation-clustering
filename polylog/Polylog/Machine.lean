import Polylog.Program
import Polylog.Assemble

/-! Compile a table per level to the executable record. There is no
supplied extraction policy. The selector scans the finite list of
eligible triples of level, vertex and center. -/
namespace Polylog.Fund
open Finset Anchor Shared
variable {V : Type} [DecidableEq V]

structure Machine (V : Type) where
  T : Series V
  τ : ℚ
  A : ℕ → Table V
  old : ℕ → Finset V → Task V
  new : ℕ → V → V → ℕ → Finset V → Task V

namespace Machine
variable (M : Machine V)

def domain (U : Finset V) (j : ℕ) := U ∩ (M.A j).exceptions (M.T.F j)
def oldList (U : Finset V) := (List.range (M.T.m+1)).filter fun j =>
  decide (M.T.active j ∧ 0 < (M.domain U j).card)
def used := (range (M.T.m+1)).filter fun j => M.T.active j

set_option maxHeartbeats 600000 in
def record (P : Plan V) (U : Finset V) : Record V where
  U := U
  d := M.T.d
  τ := M.τ
  m := M.T.m
  tests := M.used
  t j := (M.A j).t
  old := M.oldList U
  X := M.domain U
  target j := (M.T.F j).radius / 65536
  jobs j := M.old j (M.domain U j)
  step f Z :=
    match M.T.select Z with
    | none => fun s => (fun _ => true,s)
    | some (j,x,c) =>
      let F := M.T.F j
      let A := M.A j
      let J := A.family F x c (rep M.T.order (M.domain U j) (f j))
      play P M.T.order (J.pivot F) ((A.bank F c).windows (A.values F c)) Z
        (List.finRange (opponents F c).length) (fun i => M.new j c ((opponents F c).get i.1) i.2)

structure Valid (P : Plan V) : Prop where
  size : 2*P.G.verts.card ≤ 2^P.L
  depth : P.J ≤ P.L
  scale : P.Scaled M.T.m M.τ
  verts : M.T.Y ⊆ P.G.verts
  series : M.T.Valid P.G P.B
  table : ∀ j, M.T.active j → (M.A j).Valid (M.T.F j) P.G P.B
  next : ∀ j, M.T.active j → (M.A j).K = M.T.s (j+1)
  capacity : ∀ j, M.T.active j → (M.A j).s = M.T.s j
  radius : ∀ j, M.T.active j → (M.T.F j).radius * Plan.C^j = M.τ
  slots : ∀ j, M.T.active j → (M.A j).slots = 400*P.L*P.R
  padded : ∀ j, M.T.active j → (M.A j).H ≤ 2*P.L

variable {M} {P : Plan V} {U : Finset V} {j : ℕ}

theorem old_iff :
    j ∈ M.oldList U ↔ M.T.active j ∧ (M.domain U j).Nonempty := by
  simp only [oldList,List.mem_filter,List.mem_range,decide_eq_true_eq,card_pos]
  exact ⟨And.right,fun a => ⟨Nat.lt_succ_of_le a.1.1,a⟩⟩

omit [DecidableEq V] in
theorem mem_used : j ∈ M.used ↔ M.T.active j := by
  simp only [used,mem_filter,mem_range]
  exact ⟨And.right,fun a => ⟨Nat.lt_succ_of_le a.1,a⟩⟩

variable (h : M.Valid P)
include h

theorem Valid.depth_lt (mem : j ∈ M.oldList U) : j < M.T.m := by
  obtain ⟨live,x,hx⟩ := old_iff.mp mem
  have ne := card_pos.mpr (show ((M.A j).exceptions (M.T.F j)).Nonempty from
    ⟨x,(mem_inter.mp hx).2⟩)
  have size := (h.table _ live).capacity.1
  rw [h.next _ live] at size
  have := live.1
  by_contra! no
  have eq : j = M.T.m := by omega
  subst j
  rw [h.series.last] at size
  omega

theorem Valid.bundle (sub : U ⊆ M.T.Y) :
    Bundle P U M.T.d M.used (fun j => (M.A j).t) := by
  refine ⟨sub.trans h.verts,?_,?_,?_⟩
  · have z : M.T.active 0 := ⟨Nat.zero_le _,h.series.first⟩
    have root := (h.series.scene _ z).cur
    rw [h.series.set _ z,h.series.metric _ z] at root
    exact smaller (P := P) root sub
  · intro j hj
    have live := mem_used.mp hj
    have t := (h.table _ live).budget
    rw [h.series.set _ live] at t
    exact smaller (P := P) t sub
  · exact (card_filter_le _ _).trans ((card_range _).le.trans
      (Nat.succ_le_succ h.scale.1))

end Machine
end Polylog.Fund


