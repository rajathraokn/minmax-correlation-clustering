import Polylog.SupplyIndex

/-! Both the epoch number and every retained domain come from the captured tape. Retain the sliced rows for the old child and the first matrix for the joint objective. -/
namespace Polylog.Exact.SupplyBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open Fund.Packed (mask capture point entryWord arrayWord bufferWord)
open TrackBits (frame settings rawParams makeParams makeParams_machine)
open LevelBits (initial initial_eq initial_machine finalWord finalWord_eq finalWord_machine)
open EpochBits (delta delta_eq delta_machine mark mark_eq mark_machine ratio ratio_eq ratio_machine)
open JointBits (metric scale scale_eq scale_machine)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def scan (xs raw buf : Word) :=
  let cfg := makeParams raw
  let rs := cut xs cfg buf
  pack (stampIndex xs cfg buf) (walk domainAt xs rs) rs

noncomputable def scan_machine {a b d : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b) (buf : PolyComputes d) :
    PolyComputes (fun x => scan (a x) (b x) (d x)) :=
  let cfg := after raw makeParams_machine
  let rs := cut_machine xs cfg buf
  pack_computes (stampIndex_machine xs cfg buf) (walk_machine domainAt_machine xs rs) rs

variable {V : Type} [LinearOrder V] [Fintype V] (D : Sheet V) (A : Scale)
    (r : Request V) (j : ℕ)

def config := rawParams ((D.frame A).s A (j+1)) (Sheet.widthAt r j) A.L

def view :=
  pack ((D.frame A).index A j (D.reading r j)).bits
    (EventBits.domains (D.raw A r j)) (rowsOf (D.view A r j))

theorem scan_eq :
    scan (setKey node (Finset.univ : Finset V)) (config D A r j) (bufferWord (capture D.tape)) =
      view D A r j := by
  simp only [scan,config,TrackBits.makeParams_eq,stampIndex_eq,cut_eq,domains_eq]
  rfl

def firstData (scanResult : Word) :=
  discardPrefix (discardPrefix (initial (accum scanResult)))

noncomputable def firstData_machine : PolyComputes firstData :=
  second (second (after accum_computes initial_machine))

theorem firstData_eq :
    firstData (view D A r j) = metric ((D.schedule A r).scene r j).d₀ := by
  rw [firstData,view,accum_pack,rowsOf,initial_eq,row_eq,discardPrefix_pairBits,
    discardPrefix_pairBits]
  rfl

theorem firstDomain_eq :
    initial (context (view D A r j)) = setKey node ((D.schedule A r).scene r j).Y₀ := by
  rw [view,context_pack,EventBits.domains,initial_eq]
  rfl

end Polylog.Exact.SupplyBits
