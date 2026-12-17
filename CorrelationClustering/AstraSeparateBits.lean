import CorrelationClustering.AstraDotBits

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}

def testRow (ks : List κ) (w : ℕ) (u : κ → ℤ) (d : ℤ) (δ : ℚ) (v : κ → ℚ) :=
  let z := accumulate w (fun j => word (u j)) (fun j => word (v j)) ks.dedup
  let s := minus (w+1) z.1 (word d)
  let hit := leWord (w+1) (word (-δ)) s.1
  (!hit.1,z.2 + (s.2+hit.2))

def rowFee (p w : ℕ) := (p+1) * (scalarFee w + scalarFee w)

theorem testRow_spec (all : ∀ j, j ∈ xs) {M c w : ℕ} (u : κ → ℤ) (d : ℤ) (δ : ℚ)
    (v : κ → ℚ) (hu : ∀ j, |u j| ≤ M) (hd : |d| ≤ M) (hv : ∀ j, Width c (v j))
    (prec : Width w δ) (cap : Fintype.card κ*(M+c+1)+M+1 ≤ w) :
    let z := testRow xs w u d δ v
    z.1 = decide ((fun j => (u j : ℚ)) ⬝ᵥ v - d < -δ) ∧ z.2 ≤ rowFee (Fintype.card κ) w := by
  obtain ⟨eq,h,le⟩ := dot_spec all _ v (fun j => Width.int (hu j)) hv
    (by omega : Fintype.card κ*(M+c+1) ≤ w)
  have x := h.mono (by omega : Fintype.card κ*(M+c+1) ≤ w)
  have y := (Width.int hd).mono (by omega : M ≤ w)
  have neg : Width M (-(d:ℚ)) := by simpa [Width] using Width.int hd
  have sub := (h.add neg).mono cap
  rw [← sub_eq_add_neg] at sub
  have nd : Width w (-δ) := by simpa [Width] using prec
  simp only [testRow,eq,(minus_spec x y).1,(leWord_spec nd sub).1,rowFee,Nat.succ_mul (Fintype.card κ)]
  refine ⟨?_,Nat.add_le_add le
    (Nat.add_le_add (scalar_cost x y).2.2.2.1 (scalar_cost nd sub).2.2.2.2)⟩
  apply Bool.eq_iff_iff.mpr
  simp
  constructor <;> intro hlt <;> linarith

def firstBad (ks : List κ) (w : ℕ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (δ : ℚ) (v : κ → ℚ) :
    List ι → Option ι × ℕ
  | [] => (none,0)
  | l::ls =>
    let hit := testRow ks w (A l) (b l) δ v
    if hit.1 then (some l,hit.2) else
    let tail := firstBad ks w A b δ v ls
    (tail.1,hit.2+tail.2)

theorem firstBad_spec (all : ∀ j, j ∈ xs) {M c w : ℕ} (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (δ : ℚ) (v : κ → ℚ) (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (hv : ∀ j, Width c (v j)) (prec : Width w δ) (cap : Fintype.card κ*(M+c+1)+M+1 ≤ w)
    (is : List ι) :
    let z := firstBad xs w A b δ v is
    z.1 = is.find? (fun l => decide (rowSlack A b v l < -δ)) ∧
    z.2 ≤ is.length * rowFee (Fintype.card κ) w := by
  induction is with
  | nil => simp [firstBad]
  | cons l ls ih =>
    obtain ⟨val,fee⟩ := testRow_spec all (A l) (b l) δ v (small l) (bound l) hv prec cap
    change (testRow xs w (A l) (b l) δ v).1 = decide (rowSlack A b v l < -δ) at val
    simp only [firstBad,val,List.find?_cons,List.length_cons,Nat.succ_mul ls.length]
    cases decide (rowSlack A b v l < -δ) with
    | true => exact ⟨rfl,fee.trans (Nat.le_add_left _ _)⟩
    | false => exact ⟨ih.1,(Nat.add_le_add fee ih.2).trans_eq (add_comm _ _)⟩

def rowBits (m p M i : ℕ) :=
  p*(M+Cut.centerBits p M i+1)+M+1 + Cut.radiusBits m p M

variable [Fintype ι]

def separateWords (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M i : ℕ)
    (is : List ι) (v : κ → ℚ) :=
  let m := Fintype.card ι
  let p := Fintype.card κ
  let z := firstBad ks (rowBits m p M i) A b (weakPrecision m p M) v is
  (z.1.map (fun l j => (A l j : ℚ)),z.2)

theorem separateWords_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (M i : ℕ) (is : List ι) (S : Cut.State κ) (pos : 1 ≤ M)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (h : Elim.StateWidth M i S) :
    let p := Fintype.card κ
    let m := Fintype.card ι
    let z := separateWords xs A b M i is S.c
    z.1 = Cut.separate A b (weakPrecision m p M) is S.c ∧
    z.2 ≤ is.length * rowFee p (rowBits m p M i) := by
  let m := Fintype.card ι
  let p := Fintype.card κ
  have prec := (precision_width m p M pos).mono
    (show Cut.radiusBits m p M ≤ rowBits m p M i from Nat.le_add_left _ _)
  obtain ⟨val,le⟩ := firstBad_spec all A b _ S.c small bound h.1 prec (Nat.le_add_right _ _) is
  exact ⟨congrArg (Option.map (fun l j => (A l j : ℚ))) val,le⟩

#print axioms firstBad_spec
#print axioms separateWords_spec
end CorrelationClustering.Astra.Exec.Bits
