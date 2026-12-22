import Polylog.AttachIndex

namespace Polylog.Exact.Dense.Instance
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable (p : Instance)

theorem series_rows (a : p.R → Word) :
    series p.d a = WordList.encode ((List.finRange _).map a) := by
  rw [series,List.ofFn_eq_map]
  rfl

theorem series_cols (a : p.K → Word) :
    series p.e a = WordList.encode ((orderKeys (p.D.dataRows p.m)).map a) :=
  series_eq _ (p.D.key_bijective p.m) _

theorem series_flags (a : p.F → Word) :
    series p.f a = WordList.encode ((p.D.flags p.m).map a) :=
  series_eq _ (p.D.flag_listing p.m) _

theorem extended (a : p.F → Word) :
    series p.f a =
      series p.d (fun i => a (.inl i)) ++ series p.e (fun j => a (.inr j)) := by
  rw [series_flags,series_rows,series_cols,Model.flags,List.map_append,
    List.map_map,List.map_map,WordList.encode_append]
  rfl

theorem position_eq (i : p.F) : p.position i = p.cutoff.bits.length + address p.f i :=
  Faces.position_get _ (p.D.flag_listing p.m) _ _

noncomputable def flagRow (i : p.F) := intLine p.e (p.P.left i) (p.P.right i)
noncomputable def tagged (i : p.F) := pairBits ((p.position i).bits,p.flagRow i)

theorem flags : Builds integralData (fun p => series p.f p.flagRow) := by
  refine (readRows.append readPrice.units).change (fun p => ?_)
  rw [extended]
  rfl

theorem tagged_flags : Builds integralData (fun p => series p.f p.tagged) := by
  refine (flags.attach readCap.wordSize).change (fun p => ?_)
  unfold tagged
  simp only [position_eq]

end Polylog.Exact.Dense.Instance
