import Polylog.Tickets
import Polylog.Count

/-! A sweep tries every ticket at most once. Both the center and
the opponent are taken from the frozen set of anchors. -/
namespace Polylog.Fund.Page
open Anchor Shared Finset
variable {V : Type} [DecidableEq V] (D : Page V)

theorem window_unique (j : ℕ) (c : V) : (D.windows j c).Nodup := by
  unfold windows
  dsimp only
  apply List.Nodup.map
  · rintro ⟨i,u⟩ ⟨k,v⟩ h
    change Ticket.window j c i.val u = Ticket.window j c k.val v at h
    obtain ⟨_,_,a,b⟩ := Ticket.window.inj h
    exact Prod.ext (Fin.ext a) b
  · exact List.Nodup.filter _ ((List.nodup_finRange _).product List.nodup_range)

theorem at_unique (j : ℕ) : (D.ticketsAt j).Nodup := by
  unfold ticketsAt
  dsimp only
  refine List.nodup_append'.mpr ⟨by split <;> simp,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => D.window_unique j c,?_⟩
    apply (List.nodup_dedup _).imp
    intro a b ne t ta tb
    obtain ⟨i,_,_,rfl⟩ := (D.windows_iff j a t).mp ta
    obtain ⟨k,_,_,eq⟩ := (D.windows_iff j b _).mp tb
    exact ne (Ticket.window.inj eq).2.1.symm
  · intro t h m
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp m
    obtain ⟨i,_,_,rfl⟩ := (D.windows_iff j c t).mp hc
    split at h <;> simp at h

def level : Ticket V → ℕ
  | .old j => j
  | .window j _ _ _ => j

theorem at_level {j : ℕ} {t : Ticket V} (h : t ∈ D.ticketsAt j) : level t = j := by
  unfold ticketsAt at h
  dsimp only at h
  rcases List.mem_append.mp h with old|w
  · split at old
    · obtain rfl := List.mem_singleton.mp old
      rfl
    · simp at old
  · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp w
    obtain ⟨i,_,_,rfl⟩ := (D.windows_iff j c t).mp hc
    rfl

theorem tickets_unique : D.tickets.Nodup := by
  unfold tickets
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => D.at_unique j,?_⟩
  apply (List.Nodup.filter _ List.nodup_range).imp
  intro i j ne t ti tj
  exact ne ((D.at_level ti).symm.trans (D.at_level tj))

theorem window_count (j : ℕ) (c : V) :
    (D.windows j c).length ≤ (D.T.F j).anchors.card * (D.A j).slots := by
  let F := D.T.F j
  have o : (opponents F c).length ≤ F.anchors.card := by
    rw [← List.toFinset_card_of_nodup (show (opponents F c).Nodup from List.nodup_dedup _)]
    apply card_le_card
    intro x h
    have mem : x ∈ F.tests c :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp h))).2
    exact (mem_filter.mp mem).1
  unfold windows
  dsimp only
  rw [List.length_map]
  apply (List.length_filter_le _ _).trans
  change (List.finRange (opponents (D.T.F j) c).length ×ˢ
    List.range ((D.A j).bank (D.T.F j) c).count).length ≤ _
  rw [List.length_product,List.length_finRange,List.length_range]
  exact Nat.mul_le_mul o (Nat.sub_le _ _)

theorem at_count (j : ℕ) :
    (D.ticketsAt j).length ≤ 1 + (D.T.F j).anchors.card^2 * (D.A j).slots := by
  let F := D.T.F j
  let centers := (F.order.filter fun c =>
    decide (c ∈ F.anchors ∧ (F.localSet c).card ≤ (D.A j).s)).dedup
  have count : centers.length ≤ F.anchors.card := by
    rw [← List.toFinset_card_of_nodup (show centers.Nodup from List.nodup_dedup _)]
    apply card_le_card
    intro x h
    exact (of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp h))).2).1
  unfold ticketsAt
  dsimp only
  rw [List.length_append,pow_two,mul_assoc]
  apply Nat.add_le_add (by split <;> simp)
  exact (LP.flat_bound centers _ _ (D.window_count j)).trans (Nat.mul_le_mul_right _ count)

end Polylog.Fund.Page
