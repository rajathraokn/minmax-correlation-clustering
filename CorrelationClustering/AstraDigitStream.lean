import CorrelationClustering.AstraPivotAddress

namespace CorrelationClustering.Astra.Exec.Bits
abbrev StreamBits := List Bool

/-- A continuation bit and a low digit for each position, then a stop bit.
The suffix parameter avoids repeated concatenation. -/
def putDigits : ℕ → ℕ → StreamBits → StreamBits
  | 0, _, s => false :: s
  | k+1, x, s => true :: decide (x%2 = 1) :: putDigits k (x/2) s

def takeDigits : StreamBits → ℕ × StreamBits
  | true :: b :: s =>
    let z := takeDigits s
    (2*z.1 + (if b then 1 else 0),z.2)
  | _ :: s => (0,s)
  | [] => (0,[])

theorem putDigits_length (k x : ℕ) (s : StreamBits) :
    (putDigits k x s).length = 2*k+1+s.length := by
  induction k generalizing x with
  | zero => simp [putDigits,add_comm]
  | succ k ih => simp only [putDigits,List.length_cons,ih]; omega

theorem takeDigits_spec (k x : ℕ) (h : x < 2^k) (s : StreamBits) :
    takeDigits (putDigits k x s) = (x,s) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [putDigits,takeDigits,show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [putDigits,takeDigits,ih (x/2) (by omega),decide_eq_true_eq,Prod.mk.injEq,true_and,and_true]
    split <;> omega

def putNat (x : ℕ) := putDigits x.size x
def putInt (x : ℤ) (s : StreamBits) := polarity x :: putNat x.natAbs s

def takeInt : StreamBits → ℤ × StreamBits
  | b::s =>
    let z := takeDigits s
    (signed b z.1,z.2)
  | [] => (0,[])

theorem takeNat_spec (x : ℕ) (s : StreamBits) : takeDigits (putNat x s) = (x,s) :=
  takeDigits_spec _ _ (Nat.size_le.mp le_rfl) _

theorem takeInt_spec (x : ℤ) (s : StreamBits) : takeInt (putInt x s) = (x,s) := by
  simp only [putInt,takeInt,takeNat_spec,signed_abs]

def putFraction (x : Fraction) (s : StreamBits) := putInt x.1 (putNat x.2 s)

def takeFraction (s : StreamBits) : Fraction × StreamBits :=
  let u := takeInt s
  let v := takeDigits u.2
  ((u.1,v.1),v.2)

theorem takeFraction_spec (x : Fraction) (s : StreamBits) :
    takeFraction (putFraction x s) = (x,s) := by
  simp only [takeFraction,putFraction,takeInt_spec,takeNat_spec]

theorem putFraction_length {w : ℕ} {x : ℚ} (h : Width w x) (s : StreamBits) :
    (putFraction (word x) s).length ≤ 4*w+7+s.length := by
  have a : x.num.natAbs.size ≤ w+1 := Nat.size_le.mpr (fit_word h).1
  have b : x.den.size ≤ w+1 := Nat.size_le.mpr (by simpa using (fit_word h).2)
  simp only [word,putFraction,putInt,putNat,List.length_cons,putDigits_length]
  omega

#print axioms takeFraction_spec
#print axioms putFraction_length
end CorrelationClustering.Astra.Exec.Bits
