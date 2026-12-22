import Polylog.DenseProgram

/-! A problem may carry an arbitrary finite coordinate type. The
machine sees only the row vectors and price in the model's order. -/
namespace Polylog.Exact.Dense
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

structure Instance where
  V : Type
  I : Type
  [dv : DecidableEq V]
  [di : DecidableEq I]
  D : Model V I
  m : ℕ

attribute [instance] Instance.dv Instance.di

namespace Instance
variable (p : Instance)
abbrev R := p.D.Id p.m
abbrev K := p.D.Col p.m
abbrev F := p.R ⊕ p.K
abbrev nr := (p.D.dataRows p.m).length
abbrev nc := (orderKeys (p.D.dataRows p.m)).length
abbrev nf := (p.D.flags p.m).length

def d : Fin p.nr ≃ p.R := Equiv.refl _
noncomputable def e : Fin p.nc ≃ p.K := p.D.colEnum p.m
noncomputable def f : Fin p.nf ≃ p.F := p.D.flagEnum p.m

def A := matrix (p.D.dataRows p.m)
def rhs := Shared.LP.rhs (p.D.dataRows p.m)
def price := p.D.weights p.m
def P := p.D.integral p.m
noncomputable def data := dense p.d p.e p.A p.rhs p.price
noncomputable def integralData := integerTable p.d p.e p.P
def dimensions := p.D.dimensionWord p.m
def cutoff := p.D.thresholdCap p.m
def den := Faces.Program.denLimit p.R p.K p.P.peak
def scale := Faces.Program.boxScale p.R p.K p.P.peak p.cutoff
def position := p.D.offset p.m

theorem clear_eq : Builds data integralData :=
  (Builds.self data).integral (A := A) (b := rhs) (w := price) (d := d) (e := e)

theorem readRows :
    Builds integralData (fun p => series p.d (fun i => intLine p.e (p.P.A i) (p.P.rhs i))) :=
  Builds.rows (d := d) (e := e) (P := P) (Builds.self integralData)

theorem readPrice :
    Builds integralData (fun p => vector p.e (fun j => (p.P.price j:ℚ))) :=
  Builds.prices (d := d) (e := e) (P := P) (Builds.self integralData)

theorem readDimensions : Builds integralData dimensions := by
  have b := Builds.dimensions (d := d) (e := e) (P := P) (Builds.self integralData)
  refine b.change (fun p => ?_)
  rw [nc,Model.key_length]
  rfl

theorem readScales : Builds integralData (fun p =>
    WordList.Fold.pack p.den.bits p.cutoff.bits p.scale.bits) :=
  readDimensions.next Scales.machine (fun p => p.D.scale_eq p.m)

theorem readDen : Builds integralData (fun p => p.den.bits) :=
  readScales.next WordList.Fold.items_computes (fun _ => WordList.Fold.items_pack ..)
theorem readCap : Builds integralData (fun p => p.cutoff.bits) :=
  readScales.next WordList.Fold.context_computes (fun _ => WordList.Fold.context_pack ..)
theorem readScale : Builds integralData (fun p => p.scale.bits) :=
  readScales.next WordList.Fold.accum_computes (fun _ => WordList.Fold.accum_pack ..)

end Instance
end Polylog.Exact.Dense
