import Polylog.SupplyView

/-! Compute both rational scales exactly. The baseline uses the old spatial radius and the new table width uses only the slot count. -/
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

def fee (raw : Word) := ratio (scale (2^24) (context raw)) (BinaryRational.encode 4096)

noncomputable def fee_machine : PolyComputes fee :=
  ratio_machine (scale_machine (2^24) context_computes) (const_computes _)

def basis (raw prior : Word) :=
  pack (initial (context prior)) (fee raw) (pairBits (items (makeParams raw),firstData prior))

noncomputable def basis_machine {a b : Word → Word} (raw : PolyComputes a) (prior : PolyComputes b) :
    PolyComputes (fun x => basis (a x) (b x)) :=
  pack_computes (after (after prior context_computes) initial_machine)
    (after raw fee_machine) ((after (after raw makeParams_machine) items_computes).pair
      (after prior firstData_machine))

def tune (raw slots : Word) :=
  let denom := scale 12 (BinaryRational.natWords slots)
  pack (items raw) (ratio (BinaryRational.encode 1) denom) (accum raw)

noncomputable def tune_machine {a b : Word → Word} (raw : PolyComputes a) (slots : PolyComputes b) :
    PolyComputes (fun x => tune (a x) (b x)) :=
  let denom := scale_machine 12 (after slots BinaryRational.natWords_computes)
  pack_computes (after raw items_computes) (ratio_machine (const_computes _) denom)
    (after raw accum_computes)

theorem tune_eq (k l p : ℕ) (z : ℚ) :
    tune (rawParams k z l) p.bits = rawParams k (1/(12*p)) l := by
  simp only [tune,rawParams,items_pack,accum_pack,BinaryRational.natWords_bits,scale_eq,EpochBits.ratio_eq]

open Anchor
attribute [local instance] FlatNet.formHard
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {B : ℚ} (D : Sheet V) (A : Scale) (r : Request V) (j : ℕ)
    (t : Table V) (p : ((D.schedule A r).scene r j).Valid G B)

omit [DecidableRel G.hard] in
theorem basis_eq :
    basis (config D A r j) (view D A r j) = JointBits.frozen node (t.form p) := by
  rw [basis,firstDomain_eq,firstData_eq,config,TrackBits.makeParams_eq,TrackBits.settings,items_pack,
    fee,rawParams,context_pack,scale_eq,EpochBits.ratio_eq]
  rfl

end Polylog.Exact.SupplyBits
