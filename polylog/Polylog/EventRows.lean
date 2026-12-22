import Polylog.EventPackets

/-! The last position of the nonempty list of domains determines the entire history window, even at horizon zero. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def restoreAt (x : Word) :=
  let env := extractPrefix x
  let row := discardPrefix x
  let p := accum env
  let y := extractPrefix row
  let w := past (discardPrefix p) (extractPrefix p) (discardPrefix row)
  pairBits (y,fill (items env) y w (context env))

noncomputable def restoreAt_machine : PolyComputes restoreAt :=
  let env := extractPrefix_computes
  let row := discardPrefix_computes
  let p := after env accum_computes
  let y := first row
  let w := past_machine (second p) (first p) (second row)
  y.pair (fill_machine (after env items_computes) y w (after env context_computes))

noncomputable def horizon (domains : Word) := LevelBits.finalWord (WordList.Indices.run domains)

noncomputable def horizon_machine : PolyComputes horizon :=
  let proof := after WordList.Indices.run_computes LevelBits.finalWord_machine
  proof

theorem horizon_eq (f : ℕ → Word) (n : ℕ) :
    horizon (listKey f (List.range (n+1))) = n.bits := by
  rw [horizon,listKey,WordList.Indices.run_encode,List.length_map,List.length_range]
  exact LevelBits.finalWord_eq Nat.bits n

noncomputable def materialize (g ts w domains : Word) :=
  walk restoreAt (pack g ts (pairBits (horizon domains,w))) (JointBits.numbered domains)

noncomputable def materialize_machine {a b d e : Word → Word}
    (g : PolyComputes a) (ts : PolyComputes b) (w : PolyComputes d) (domains : PolyComputes e) :
    PolyComputes (fun x => materialize (a x) (b x) (d x) (e x)) :=
  walk_machine restoreAt_machine
    (pack_computes g ts ((after domains horizon_machine).pair w))
    (after domains JointBits.numbered_machine)

theorem materialize_eq (g ts w : Word) (n : ℕ) (f out : ℕ → Word)
    (ok : ∀ i, fill g (f i) (past w n.bits i.bits) ts = out i) :
    materialize g ts w (listKey f (List.range (n+1))) =
      listKey (fun i => pairBits (f i,out i)) (List.range (n+1)) := by
  rw [materialize,horizon_eq,TrackBits.number_range]
  refine walk_eq (List.range (n+1)) (fun i => pairBits (f i,i.bits))
    (fun i => pairBits (f i,out i)) ?_
  intro i _
  simp only [restoreAt,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,ok]

end Polylog.Exact.EventBits
