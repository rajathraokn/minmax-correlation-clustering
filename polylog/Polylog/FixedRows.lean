import Polylog.IntActions
import Polylog.FlagData

namespace Polylog.Exact.Dense.Instance
open Shared.LP Faces
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable (p : Instance)

theorem coeff_eq (a : p.K → ℤ) :
    UnitBox.coeffs (orderKeys (p.D.dataRows p.m)) a = vector p.e (fun j => a j) := by
  simp only [UnitBox.coeffs,Fund.Packed.fields_eq,UnitBox.scalar_eq]
  rfl

theorem line_eq (q : p.D.Ask p.m) (i : Index p.R p.K) :
    UnitBox.line (orderKeys (p.D.dataRows p.m)) q i = intLine p.e (q.A i) (q.rhs i) := by
  rw [UnitBox.line,coeff_eq,UnitBox.scalar_eq]
  rfl

noncomputable def mainRow (i : p.R) :=
  intLine p.e (fun j => (p.scale:ℤ)*p.P.A i j) (p.P.rhs i)

noncomputable def costs :=
  vector p.e (fun j => (((p.scale:ℤ)*((p.den:ℤ)^2*p.P.price j):ℤ):ℚ))

theorem main_build : Builds integralData (fun p => series p.d p.mainRow) := by
  refine readRows.visit readScale ?_
  let k := fun q : Sigma R => q.1.scale.bits
  let row := fun q : Sigma R => intLine q.1.e (q.1.P.A q.2) (q.1.P.rhs q.2)
  exact (Builds.right k row).rescale (Builds.left k row)

theorem costs_build : Builds integralData costs := by
  have sq : Builds integralData (fun p => (p.den ^ 2).bits) :=
    (readDen.times readDen).change (fun p => by rw [pow_two])
  refine ((readPrice.intVector_mul sq).intVector_mul readScale).change (fun p => ?_)
  simp only [costs,Nat.cast_pow]

theorem price_eq : (p.D.plan p.m).price = p.costs := by
  change p.P.chargeWord p.P.peak (orderKeys (p.D.dataRows p.m)) = _
  rw [Program.chargeWord,coeff_eq]
  rfl

theorem base_eq :
    WordList.encode (p.P.baseWords p.P.peak (orderKeys (p.D.dataRows p.m)) (List.finRange _)) =
      series p.d p.mainRow := by
  rw [series_rows,Program.baseWords]
  apply congrArg WordList.encode
  apply congrArg (fun f => List.map f (List.finRange _))
  funext i
  rw [line_eq]
  rfl

theorem price_build : Builds integralData (fun p => (p.D.plan p.m).price) :=
  costs_build.change (fun p => p.price_eq.symm)

end Polylog.Exact.Dense.Instance
