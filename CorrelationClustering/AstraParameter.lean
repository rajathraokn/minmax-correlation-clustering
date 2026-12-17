import CorrelationClustering.AstraNatRate

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Code

def pivotCode (p M : ℕ) :=
  fact p * power (lit p * power (lit M) 2) p

def gainCode (p M : ℕ) :=
  power (lit p+lit 1) 3 * power (lit M) 2 * pivotCode p M

def precisionCode (m p M : ℕ) :=
  let g := gainCode p M
  lit 2 * pivotCode p M * (g + lit 1) * power g m

def radiusCode (m p M : ℕ) :=
  precisionCode m p M * (lit p * lit M + lit 1)

def stepCode (p : ℕ) := lit 128 * (lit p + lit 1)

def radiusWidthCode (m p M : ℕ) :=
  (lit p+lit 1)*(lit M+lit 1)*((lit 3*lit p+lit 5)*(lit m+lit 2)+lit 1)

def fuelWidthCode (m p M : ℕ) :=
  lit p*lit p + (radiusWidthCode m p M*lit 2 + lit 4*(lit p+lit 1))*lit p + lit 1

/-- Canonical by construction, with no division or gcd pass. -/
def unitRat : ℕ → ℚ
  | 0 => 0
  | d+1 => ⟨1,d+1,Nat.succ_ne_zero _,Nat.coprime_one_left _⟩

theorem unitRat_eq (d : ℕ) : unitRat d = 1/(d : ℚ) := by
  cases d with
  | zero => simp [unitRat]
  | succ d =>
    have h := Rat.num_divInt_den (unitRat (d+1))
    rw [Rat.divInt_eq_div] at h
    simpa [unitRat] using h.symm

theorem pivotCode_eq (p M : ℕ) (pos : 1 ≤ M) : (pivotCode p M).val = pivotDen p M := by
  cases p with
  | zero => simp [pivotCode,pivotDen]
  | succ p =>
    have h : 1 ≤ (p+1)*M^2 := Nat.mul_pos (Nat.succ_pos p) (by positivity)
    simp [pivotCode,pivotDen,gramBound,max_eq_left h]

theorem gainCode_eq (p M : ℕ) (pos : 1 ≤ M) : (gainCode p M).val = pivotGain p M := by
  simp [gainCode,pivotGain,pivotCode_eq p M pos]

theorem precisionCode_eq (m p M : ℕ) (pos : 1 ≤ M) :
    unitRat (precisionCode m p M).val = weakPrecision m p M := by
  simp [unitRat_eq,precisionCode,gainCode_eq p M pos,pivotCode_eq p M pos,weakPrecision]

theorem radiusCode_eq (m p M : ℕ) (pos : 1 ≤ M) :
    (radiusCode m p M).val = Cut.radiusDen m p M := by
  simp [radiusCode,precisionCode,Cut.radiusDen,gainCode_eq p M pos,pivotCode_eq p M pos]

theorem stepCode_eq (p : ℕ) : unitRat (stepCode p).val = Cut.step p := by
  simp [unitRat_eq,stepCode,Cut.step]

theorem fuelWidthCode_eq (m p M : ℕ) : (fuelWidthCode m p M).val = fuelWidth m p M := by
  simp [fuelWidthCode,radiusWidthCode,fuelWidth,Cut.radiusBits,Cut.limit]

variable {m p M H : ℕ}

theorem parameter_fits (big : 128 ≤ H) (hm : m ≤ H) (hp : p ≤ H) (hc : M ≤ H) :
    Code.Fits H (precisionCode m p M) 24 ∧ Code.Fits H (radiusCode m p M) 24 ∧
    Code.Fits H (stepCode p) 24 ∧ Code.Fits H (fuelWidthCode m p M) 24 := by
  have two : 2 ≤ H := by omega
  have c (n : ℕ) (h : n ≤ 128) := leaf two (h.trans big)
  have x := leaf two hp
  have y := leaf two hc
  have a := c 1 (by decide)
  have b := c 2 (by decide)
  have sq := y.pow two
  have D := (factorial two hp).mul ((x.mul sq).pow hp)
  have G := (((x.add a).pow (show 3 ≤ H by omega)).mul sq).mul D
  have d := (((b.mul D).mul (G.add a)).mul (G.pow hm))
  have r := d.mul ((x.mul y).add a)
  have s := (leaf two big).mul (x.add a)
  have z := ((x.add a).mul (y.add a)).mul
    (((((c 3 (by decide)).mul x).add (c 5 (by decide))).mul ((leaf two hm).add b)).add a)
  have w := ((x.mul x).add (((z.mul b).add ((c 4 (by decide)).mul (x.add a))).mul x)).add a
  exact ⟨d.widen (by decide),r.widen (by decide),s.widen (by decide),w.widen (by decide)⟩

#print axioms precisionCode_eq
#print axioms radiusCode_eq
#print axioms parameter_fits
end CorrelationClustering.Astra.Exec.Bits
