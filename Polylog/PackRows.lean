import Polylog.MachineBox
import Mathlib.Data.List.OfFn

namespace Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.BitMachine
variable {I K : Type} (rs : List I) (ks : List K)

def start (r n : ℕ) := pair (List.replicate n true)
  (pair (List.replicate r true) (pair (Nat.bits 1) []))

def coeffs (a : K → ℤ) := fields (List.ofFn fun j => scalar (a (ks.get j)))
def line (Q : Faces.Question I K) (i : I) := pair (coeffs ks (Q.A i)) (scalar (Q.rhs i))

theorem start_append (r n : ℕ) (w : Word) :
    start r n ++ w = pair (List.replicate n true)
      (pair (List.replicate r true) (pair (Nat.bits 1) w)) := by
  simp only [start,pair,List.append_nil,List.append_assoc]

theorem packed_lines (Q : Faces.Question I K) :
    encode (pack rs ks Q) =
      start rs.length ks.length ++ WordList.encode (rs.map (line ks Q)) := by
  have lines : List.ofFn (fun j => line ks Q (rs.get j)) = rs.map (line ks Q) := by
    rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [start_append,← lines,encode,Fund.Packed.fields_eq]
  rfl

end Polylog.Exact.UnitBox
