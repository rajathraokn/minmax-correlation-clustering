import CorrelationClustering.AstraFuelTick

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ]

abbrev ScanAnswer (κ : Type*) := ((Option (Cut.Vec κ) × ℕ) × ℕ) × ℕ

/-- The structural bound starts at fuel + 1. The binary counter controls
the stop and the index used by widths. Only a nonzero cut advances it. -/
def clockLoop (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ) (d : ℕ) :
    ℕ → ℕ → ℕ → Cut.State κ → ScanAnswer κ × ℕ
  | 0, _, _, _ => ((((none,0),0),0),0)
  | gas+1, fuel, i, S =>
    if emptyFuel d fuel then ((((none,0),0),0),tickFee d) else
    let w := widths m js.length M i
    let ans := scanTest js A b is w.1 δ S.c
    match ans.1 with
    | none => ((((some S.c,0),ans.2),w.2),tickFee d)
    | some a =>
      let v := (Elim.store ks (0 : ℚ) a).1
      if scanZero M v js then ((((none,0),ans.2),w.2),tickFee d) else
        let z := scanMove cmp ks js w.1 t S v
        let u := tick d fuel i
        let next := clockLoop cmp ks js m A b M is δ t d gas u.1 u.2 z.1.1.1
        let y := next.1
        ((((y.1.1.1,z.1.1.2+y.1.1.2),y.1.2+(ans.2+z.1.2)),y.2+(w.2+z.2)),next.2+tickFee d)

theorem clockLoop_spec (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ)
    (d k i : ℕ) (S : Cut.State κ) (fit : i+k < 2^d) :
    let z := clockLoop cmp ks js m A b M is δ t d (k+1) k i S
    z.1 = scanCuts cmp ks js m A b M is δ t k i S ∧ z.2 ≤ (k+1)*tickFee d := by
  induction k generalizing i S with
  | zero =>
    simp [clockLoop,scanCuts,emptyFuel_spec (by positivity : 0 < 2^d)]
  | succ k ih =>
    have step := tick_spec fit
    have test := emptyFuel_spec (show k+1 < 2^d by omega)
    have early : tickFee d ≤ (k+1+1)*tickFee d := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only
    rw [clockLoop,scanCuts,test]
    simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false]
    cases hit : (scanTest js A b is (widths m js.length M i).1 δ S.c).1 with
    | none => exact ⟨rfl,early⟩
    | some a =>
      by_cases zero : scanZero M (Elim.store ks (0 : ℚ) a).1 js = true
      · simp only [if_pos zero]
        exact ⟨trivial,early⟩
      · have next (T : Cut.State κ) := ih (i+1) T (by omega)
        simp only [if_neg zero,step,(next _).1]
        rw [Nat.succ_mul (k+1)]
        exact ⟨trivial,Nat.add_le_add_right (next _).2 _⟩

def clockScan (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ)
    (k : ℕ) (S : Cut.State κ) :=
  let z := clockLoop cmp ks js m A b M is δ t k.size (k+1) k 0 S
  (z.1,k.size+z.2)

theorem clockScan_spec (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (δ t : ℚ)
    (k : ℕ) (S : Cut.State κ) :
    let z := clockScan cmp ks js m A b M is δ t k S
    z.1 = scanCuts cmp ks js m A b M is δ t k 0 S ∧ z.2 ≤ clockCap k := by
  have h := clockLoop_spec cmp ks js m A b M is δ t k.size k 0 S
    (by rw [zero_add]; exact Nat.size_le.mp le_rfl)
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

#print axioms clockLoop_spec
#print axioms clockScan_spec
end CorrelationClustering.Astra.Exec.Bits
