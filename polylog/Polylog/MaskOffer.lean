import Polylog.MaskParts
import Polylog.FixedTrace
import Mathlib.Data.List.Nodup

namespace Polylog.Exact.Faces
open Votes
variable {I K : Type} [DecidableEq I] [DecidableEq K]

theorem replay_parts (order : List (I ⊕ K)) (nd : order.Nodup)
    (all : ∀ i, i ∈ order) (cap : ℕ) (bs : List Bool) :
    let ws := prices cap
    let s := replayMask (offers order cap) cap bs
    (∀ i, i ∈ s.1 ↔ enabled bs (ws.length + order.idxOf i) = true) ∧
    (s.2:ℚ) = (cap:ℚ) + ((amounts ws 0).map (Layout.delta bs)).sum := by
  let ws := prices cap
  have sum : ws.sum ≤ cap :=
    (discounts_sum _ cap (Nat.le_pow_clog (by decide : 1 < 2) _)).le
  have part := price_part (I := I) (K := K) bs ws 0 (∅,cap) sum
  have eq : replayMask (offers order cap) cap bs =
      fromIndex bs (offers order cap) 0 (∅,cap) := by
    rw [replayMask,fromIndex_zip,List.drop_zero]
  dsimp only
  rw [eq,offers,fromIndex_append,List.length_map,Nat.zero_add,flag_cost]
  refine ⟨fun i => ?_,part.2⟩
  rw [flag_in _ _ nd,part.1]
  simp only [Finset.notMem_empty,false_or,all i,true_and]

end Polylog.Exact.Faces

namespace Polylog.Shared.LP.Model
open Exact
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

theorem flags_nodup : (D.flags m).Nodup := by
  have len : (D.flags m).length = Fintype.card (D.Id m ⊕ D.Col m) := by
    rw [flags_length,Fintype.card_sum,Fintype.card_fin]
  exact List.nodup_iff_injective_get.mpr (UnitBox.listing _ (D.covers m) len).1

end Polylog.Shared.LP.Model
