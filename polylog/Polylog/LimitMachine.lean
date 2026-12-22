import Polylog.BitNat
import Polylog.StaticScale

/-! Scale factors for the prepared LP. On the input tape the row
and column counts are unary while the peak is binary. -/
namespace Polylog.Exact.BitNat
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open BinaryArithmetic

noncomputable def readBits {u : Word → Word} (hu : PolyComputes u) :
    Computes (fun x => value (u x)) := by
  simpa only [Function.comp_def,normalize_eq_bits] using
    hu.comp BinaryDivision.normalize_computes

noncomputable def limit {f g : Word → ℕ} {u : Word → Word}
    (hf : Computes f) (hu : PolyComputes u) (hg : Computes g) :
    Computes (fun x => Gram.limit (f x) (u x).length (g x)) :=
  times (fact hu) (power (times hf (square hg)) hu)

end Polylog.Exact.BitNat

namespace Polylog.Exact.Scales
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold BitNat

def rows (x : Word) := (items x).length
def cols (x : Word) := (context x).length
def peak (x : Word) := BinaryArithmetic.value (accum x)
def flags (x : Word) := rows x + cols x
def count (x : Word) := rows x + (2*flags x + 1)
def den (x : Word) := Gram.limit (flags x) (cols x) (peak x)
def fee (x : Word) := Gram.priceLimit (flags x) (cols x) (peak x) * den x ^ 2
def bound (x : Word) := peak x + den x ^ 2 * peak x + fee x
def scale (x : Word) := Gram.limit (count x + cols x) (cols x) (bound x) + 1

noncomputable def row_machine : Computes rows := length items_computes
noncomputable def col_machine : Computes cols := length context_computes
noncomputable def peak_machine : Computes peak := readBits accum_computes
noncomputable def flag_machine : Computes flags := plus row_machine col_machine
noncomputable def count_machine : Computes count :=
  plus row_machine (plus (times (literal 2) flag_machine) (literal 1))
noncomputable def den_machine : Computes den := limit flag_machine context_computes peak_machine
noncomputable def fee_machine : Computes fee :=
  times (times col_machine (times peak_machine den_machine)) (square den_machine)
noncomputable def bound_machine : Computes bound :=
  plus (plus peak_machine (times (square den_machine) peak_machine)) fee_machine
noncomputable def scale_machine : Computes scale :=
  plus (limit (plus count_machine col_machine) context_computes bound_machine) (literal 1)

def run (x : Word) := pack (den x).bits (fee x).bits (scale x).bits

noncomputable def machine : PolyComputes run :=
  pack_computes den_machine fee_machine scale_machine

end Polylog.Exact.Scales
