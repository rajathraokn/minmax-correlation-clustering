import Polylog.Tickets

/-! Termination of a single traversal needs only the current capacity.
Both child types have at most half that capacity. Reference size and
epoch addresses are needed only to count work across many traversals. -/
namespace Polylog.Fund.Page
open Anchor Finset
variable {V : Type} [DecidableEq V] (D : Page V) (P : Plan V) (r : Request V)

structure Matches : Prop where
  valid : (Blueprint.blank D).Valid P
  depth : r.m = D.T.m
  same : r.Y = D.T.Y
  metric : r.d = D.T.d
  scale : r.τ = D.τ
  bound : ∀ j, D.T.active j → (D.A j).s ≤ r.k
  two : ∀ j, D.T.active j → 2 ≤ (D.A j).H

def merge (f : Ticket V → Blueprint V) :=
  Blueprint.branch D (fun j => f (.old j))
    (fun j c v w => f (.window j c ((opponents (D.T.F j) c).idxOf v) w))

variable {D P r} (h : D.Matches P r)
include h

theorem Matches.collect {f : Ticket V → Blueprint V}
    (ok : ∀ t ∈ D.tickets, (D.request P t).accepts P (f t)) :
    r.accepts P (D.merge f) := by
  unfold Request.accepts
  rw [h.depth,h.same,h.metric,h.scale]
  apply Blueprint.Checked.branch h.valid
  · intro j a lt
    exact ok _ (D.old_mem a lt)
  · intro j a c hc reg
    dsimp only
    intro i hi size
    have chk := ok _ (D.fresh_mem h.valid a hc reg i hi size)
    rw [request_window] at chk
    have nodup : (opponents (D.T.F j) c).Nodup := List.nodup_dedup _
    rw [List.get_idxOf nodup]
    exact chk

theorem Matches.old_bound {j : ℕ} (a : D.T.active j) :
    (D.oldRequest j).Y.card ≤ (D.oldRequest j).k ∧ 2*(D.oldRequest j).k ≤ r.k := by
  have p := h.valid.table j a
  change (D.A j).Valid (D.T.F j) P.G P.B at p
  have le : ((D.A j).exceptions (D.T.F j) ∩ D.T.Y).card ≤
      ((D.A j).exceptions (D.T.F j)).card := card_le_card inter_subset_left
  have small := p.capacity.1
  refine ⟨le.trans (by change _ ≤ (D.A j).K; omega),?_⟩
  exact (Nat.mul_le_mul_right _ (h.two j a)).trans (p.quota.trans (h.bound j a))

theorem Matches.window_bound {j : ℕ} (a : D.T.active j) {c : V}
    {i : Table.Index (D.T.F j) c × ℕ} (size : D.fits j c i) :
    (D.windowRequest P j c i).Y.card ≤ (D.windowRequest P j c i).k ∧
      2*(D.windowRequest P j c i).k ≤ r.k := by
  have two := h.two j a
  have pos : 0 < (D.A j).H := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact size
  · exact (Nat.mul_le_mul_right _ two).trans
      ((Nat.mul_div_le (D.A j).s (D.A j).H).trans (h.bound j a))

theorem Matches.smaller {t : Ticket V} (mem : t ∈ D.tickets) :
    (D.request P t).Y.card ≤ (D.request P t).k ∧ 2*(D.request P t).k ≤ r.k := by
  obtain ⟨j,a,mj⟩ := (D.at_iff t).mp mem
  unfold ticketsAt at mj
  rcases List.mem_append.mp mj with old|fresh
  · split at old
    · obtain rfl := List.mem_singleton.mp old
      exact h.old_bound a
    · simp at old
  · obtain ⟨c,_,mt⟩ := List.mem_flatMap.mp fresh
    obtain ⟨i,_,size,rfl⟩ := (D.windows_iff j c t).mp mt
    rw [request_window]
    exact h.window_bound a size

end Polylog.Fund.Page
