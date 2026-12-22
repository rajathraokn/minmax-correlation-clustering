import Polylog.LimitMachine
import Polylog.FixedTrace

namespace Polylog.Exact.Scales
open OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold Faces

def input (r n M : ℕ) := pack (List.replicate r true) (List.replicate n true) M.bits

variable (I K : Type) [Fintype I] [Fintype K] (M : ℕ)

theorem scales_eq :
    let cap := Program.cutoff I K M
    run (input (Fintype.card I) (Fintype.card K) M) =
      pack (Program.denLimit I K M).bits cap.bits (Program.boxScale I K M cap).bits := by
  simp only [run,input,scale,bound,fee,den,count,flags,rows,cols,peak,items_pack,context_pack,
    accum_pack,BinaryArithmetic.value_bits,List.length_replicate,Program.boxScale,
    Program.denLimit,Program.magnitude,Program.cutoff,Program.amountLimit,Index,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit]

end Polylog.Exact.Scales

namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
open OAI.MetricKMedianRecovery.BitMachine
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def dimensionWord :=
  Scales.input (D.dataRows m).length (Fintype.card (D.Col m)) (D.cap m)

def scaleWord :=
  WordList.Fold.pack (Program.denLimit (D.Id m) (D.Col m) (D.cap m)).bits
    (D.thresholdCap m).bits
    (Program.boxScale (D.Id m) (D.Col m) (D.cap m) (D.thresholdCap m)).bits

theorem dimension_length {h : ℕ} (ht : D.DenseHeight m h) :
    let r := (D.dataRows m).length
    let n := Fintype.card (D.Col m)
    (D.dimensionWord m).length ≤ 2*r + 2*n + Clear.digits n h + 3 := by
  have b := D.cap_bound m ht
  have le : (D.cap m).size ≤ Clear.digits (Fintype.card (D.Col m)) h + 1 :=
    Nat.size_le.mpr (b.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))
  simp only [dimensionWord,Scales.input,WordList.Fold.length_pack,List.length_replicate,
    Nat.size_eq_bits_len]
  omega

theorem scale_eq : Scales.run (D.dimensionWord m) = D.scaleWord m := by
  have h := Scales.scales_eq (D.Id m) (D.Col m) (D.cap m)
  rw [Fintype.card_fin] at h
  exact h

theorem scale_steps :
    Nonempty (Turing.TM2OutputsInTime Scales.machine.program.machine (D.dimensionWord m)
      (some (D.scaleWord m)) (Scales.machine.time.eval (D.dimensionWord m).length)) := by
  rw [← scale_eq]
  exact ⟨Scales.machine.outputs _⟩

end Polylog.Shared.LP.Model
