import Polylog.SlotRows
import Polylog.DecideVotes

namespace Polylog.Exact.Faces.Program
open Votes OAI.MetricKMedianRecovery.BitMachine
open UnitBox (line)
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) (M : ℕ) (ks : List K) (order : List (I ⊕ K)) (rs : List I)

theorem charge_eq (s : Finset (I ⊕ K)) (j : ℕ) :
    line ks (P.fixed M s j) (.inr (.inr ())) =
      UnitBox.pair (P.chargeWord M ks) (Fund.Packed.rational j) := by
  change UnitBox.pair _ (UnitBox.scalar (j:ℤ)) = _
  rw [UnitBox.scalar_eq,Fund.Packed.rational_eq,Int.cast_natCast]
  rfl

theorem template_query (nd : order.Nodup) (all : ∀ i, i ∈ order) (bs : List Bool) :
    let cap := cutoff I K M
    let s := replayMask (offers order cap) cap bs
    (P.template M ks order rs).query bs =
      UnitBox.encode (UnitBox.pack (entries rs order) ks (P.fixed M s.1 s.2)) := by
  let c := cutoff I K M
  let s := replayMask (offers order c) c bs
  have h := replay_parts order nd all c bs
  have due : (P.template M ks order rs).due bs = (s.2:ℚ) := h.2.symm
  have middle :
      (([false,true] ×ˢ order).map (P.slot M ks order)).map (chosen bs) =
        (([false,true] ×ˢ order).map fun p => Sum.inr (Sum.inl p)).map
          (line ks (P.fixed M s.1 s.2)) := by
    rw [List.map_map,List.map_map]
    exact congrArg (fun f => List.map f ([false,true] ×ˢ order))
      (funext (P.slot_eq M ks order bs s.1 s.2 h.1))
  have base : (rs.map Sum.inl).map (line ks (P.fixed M s.1 s.2)) = P.baseWords M ks rs := by
    rw [List.map_map]
    rfl
  change _ = UnitBox.encode (UnitBox.pack _ _ (P.fixed M s.1 s.2))
  rw [Layout.query,due,UnitBox.packed_lines]
  simp only [template,entries,List.map_append,WordList.encode_append,base,middle,
    List.map_cons,List.map_nil,charge_eq,List.append_assoc]
  rfl

end Polylog.Exact.Faces.Program
