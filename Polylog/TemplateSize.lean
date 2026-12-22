import Polylog.LayoutSize
import Polylog.SlotModel

namespace Polylog.Exact.Faces
open Votes

theorem price_member (ws : List ℕ) {w : ℕ} (hw : w ∈ ws) : w ≤ ws.sum := by
  induction ws with
  | nil => simp at hw
  | cons a ws ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hw with rfl|h
    · omega
    · have := ih h
      omega

theorem amounts_le {ws : List ℕ} {a : ℕ × ℕ} (h : a ∈ amounts ws 0) :
    a.1 ≤ ws.length ∧ a.2 ≤ ws.sum := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  have b := List.snd_lt_of_mem_zipIdx hp
  exact ⟨Nat.le_of_lt b,price_member ws (List.fst_mem_of_mem_zipIdx hp)⟩

theorem replay_le {I K : Type} [DecidableEq I] [DecidableEq K]
    (l : List (Offer I K)) (cap : ℕ) (bs : List Bool) :
    (replayMask l cap bs).2 ≤ cap := by
  have le (ps : List (Offer I K × Bool)) (s : Call I K) :
      (ps.foldl follow s).2 ≤ s.2 := by
    induction ps generalizing s with
    | nil => exact le_rfl
    | cons a ps ih =>
      rw [List.foldl_cons]
      apply (ih _).trans
      rcases a with ⟨a,b⟩
      cases a <;> cases b <;> simp [follow,propose]
  exact le _ (∅,cap)

namespace Program
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) (M : ℕ) (ks : List K) (order : List (I ⊕ K)) (rs : List I)

theorem template_size {b : ℕ}
    (cap : cutoff I K M ≤ 2^b)
    (steps : (offers order (cutoff I K M)).length ≤ b)
    (small : ∀ bs, ((P.template M ks order rs).query bs).length ≤ b) :
    (P.template M ks order rs).Budgeted b := by
  let ws := prices (cutoff I K M)
  have both : ws.length + order.length ≤ b := by
    simpa only [offers,List.length_append,List.length_map] using steps
  have sum : ws.sum = cutoff I K M :=
    discounts_sum _ _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  refine ⟨cap,?_,?_,?_,?_,small⟩
  · simp only [template,List.length_map,List.length_product,List.length_cons,List.length_nil]
    omega
  · change (amounts ws 0).length ≤ 2*b
    rw [amounts,List.length_map,List.length_zipIdx]
    omega
  · intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact (Nat.add_le_add_left List.idxOf_le_length _).trans both
  · intro a ha
    have le := amounts_le (ws := ws) ha
    exact ⟨le.1.trans (by omega),le.2.trans (sum.le.trans cap)⟩

end Program
end Polylog.Exact.Faces
