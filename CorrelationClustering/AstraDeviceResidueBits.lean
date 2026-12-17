import CorrelationClustering.AstraDeviceDepthThreshold

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Claude Code Opus 5.5 (medium), adapted to the project bit tapes. -/
def residueValue : Tape → ℕ
  | [] => 0
  | b::bs => b.toNat + 2 * residueValue bs

def flipCarry : Bool → Tape → Tape
  | _, [] => []
  | c,b::bs => ((!b) ^^ c) :: flipCarry (c && !b) bs

theorem residue_complement (bs : Tape) :
    residueValue (flipCarry false bs) + residueValue bs + 1 = 2 ^ bs.length := by
  induction bs with
  | nil => simp [residueValue,flipCarry]
  | cons b bs ih =>
    cases b <;> simp [residueValue,flipCarry,pow_succ] <;> omega

theorem residue_negate (bs : Tape) :
    residueValue (flipCarry true bs) =
      if residueValue bs = 0 then 0 else 2 ^ bs.length - residueValue bs := by
  induction bs with
  | nil => simp [residueValue,flipCarry]
  | cons b bs ih =>
    have h1 := residue_complement bs
    cases b <;> simp [residueValue,flipCarry,pow_succ] <;> split_ifs at * <;> omega

theorem residue_recover (bits : List Bool) (p : ℕ) (strict : Bool)
    (bound : p < 2 ^ bits.length)
    (residue : residueValue bits = if p = 0 then 0 else 2 ^ bits.length - p)
    (pos : strict = true → 0 < p) :
    residueValue (flipCarry (!strict) bits) = p - strict.toNat := by
  cases strict with
  | true =>
    show residueValue (flipCarry false bits) = p - 1
    have hp := pos rfl
    have h := residue_complement bits
    rw [if_neg (by omega)] at residue
    omega
  | false =>
    show residueValue (flipCarry true bits) = p - 0
    rw [residue_negate]
    split_ifs at residue ⊢ <;> omega

#print axioms residue_complement
#print axioms residue_negate
#print axioms residue_recover
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
