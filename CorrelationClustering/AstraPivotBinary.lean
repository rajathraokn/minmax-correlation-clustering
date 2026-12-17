import CorrelationClustering.AstraPivotCell
import CorrelationClustering.AstraPivotPower

namespace CorrelationClustering.Astra.Exec.Bits
open LP.Elim
variable {κ : Type*} [DecidableEq κ]

abbrev Words (κ : Type*) := κ → κ → Fraction

def encodeMat (A : Mat κ) : Words κ := fun j k => word (A j k)

def nonzero (b : ℕ) (u : Fraction) := !(compareLE (b+1) u.1.natAbs 0 0)

theorem nonzero_spec {b : ℕ} {x : ℚ} (h : Width b x) :
    nonzero b (word x) = decide (x ≠ 0) := by
  rw [nonzero,word,compare_spec _ _ 0 0 (fit_word h).1 (by positivity) (by decide)]
  simp [Rat.num_eq_zero]

/-- Force the row tables before returning a matrix of word lookups. -/
@[noinline] def fill (xs : List κ) (A : Words κ) : Words κ × ℕ :=
  let t := store xs ((fun _ => ((0:ℤ),1)),0) fun j => store xs ((0:ℤ),1) (A j)
  (fun i => (t.1 i).1,t.2 * xs.length)

theorem fill_eq {xs : List κ} (all : ∀ i, i ∈ xs) (A : Words κ) : (fill xs A).1 = A := by
  simp only [fill,store_eq all]

theorem fill_size (xs : List κ) (A : Words κ) : (fill xs A).2 = xs.length^2 := by
  simp [fill,store,sq]

def flipWord (x : Fraction) : Fraction := (-x.1,x.2)

def fee (b : ℕ) := 3 * scalarFee (3*b) + (b+1) + 1

/-- Charge one fee per pivot test, matrix entry and product. This measures
scalar arithmetic. The cost of the index and list operations is separate. -/
def eliminate (xs : List κ) (b : ℕ) : List κ → Words κ → Output
  | [], _ => ((1,1),0)
  | i::is, A =>
    match xs.find? (fun j => nonzero b (A j i)) with
    | none => ((0,1),(xs.length+1)*fee b)
    | some j =>
      let B := fun u => A (Equiv.swap i j u)
      let t := fill xs fun u v => (pivotCell b B i u v).1
      let z := eliminate xs b is t.1
      let y := times (b+1) (B i i) z.1
      (if i = j then y.1 else flipWord y.1,z.2 + (t.2+xs.length+1)*fee b)

theorem first_width {xs : List κ} {b : ℕ} {is : List κ} {A : Mat κ} (h : During xs b is A) :
    Width b (LP.Elim.run xs is A) ∧ ∀ j k, Width b (A j k) := by
  cases is with
  | nil => exact h
  | cons i is => exact (show _ ∧ _ from h).1

theorem flip_spec (i j : κ) (x : ℚ) :
    (if i = j then word x else flipWord (word x)) = word (parity i j * x) := by
  by_cases e : i = j <;> simp [e,flipWord,parity,word]

theorem eliminate_spec {xs : List κ} (all : ∀ i, i ∈ xs) (b : ℕ) (is : List κ)
    (A : Mat κ) (h : During xs b is A) :
    eliminate xs b is (encodeMat A) =
      (word (LP.Elim.run xs is A),(counted xs is A).2 * fee b) := by
  induction is generalizing A with
  | nil => simp [eliminate,LP.Elim.run,word,counted]
  | cons i is ih =>
    have small := (first_width h).2
    have test : (fun j => nonzero b (encodeMat A j i)) =
        (fun j => decide (A j i ≠ 0)) := funext fun j => nonzero_spec (small j i)
    rw [eliminate,test,LP.Elim.run,counted]
    cases hit : xs.find? (fun j => decide (A j i ≠ 0)) with
    | none => rfl
    | some j =>
      have nz : A j i ≠ 0 := by simpa using List.find?_some hit
      let B := exchange A i j
      have pivot : B i i ≠ 0 := by simpa [B,exchange] using nz
      have bound (u v) : Width b (B u v) := small _ _
      rw [During] at h
      have path := h.2 j hit
      rw [table_eq all] at path
      have cells : (fun u v => (pivotCell b (fun l => encodeMat A (Equiv.swap i j l))
          i u v).1) = encodeMat (LP.Elim.sweep B i) := by
        funext u v
        exact (pivotCell_spec b B i u v bound pivot).1
      have prod := (times_spec (bound i i) (first_width path).1).1
      simp only [fill_eq all,fill_size,cells,table_eq all,table_size,add_mul]
      rw [ih (LP.Elim.sweep B i) path]
      change (if i = j then (times (b+1) (word (B i i))
          (word (LP.Elim.run xs is (LP.Elim.sweep B i)))).1 else
        flipWord (times (b+1) (word (B i i))
          (word (LP.Elim.run xs is (LP.Elim.sweep B i)))).1,_) = _
      rw [prod,flip_spec]


theorem fees (b : ℕ) (A : Mat κ) (i j k : κ) (x : ℚ) (small : ∀ j k, Width b (A j k))
    (nz : A i i ≠ 0) (hx : Width b x) :
    b+1 ≤ fee b ∧ (pivotCell b (encodeMat A) i j k).2 ≤ fee b ∧
    (times (b+1) (word (A i i)) (word x)).2 + 1 ≤ fee b := by
  have cell := (pivotCell_spec b A i j k small nz).2
  have trans := (scalar_cost (small i i) hx).1.trans (scalar_mono (by omega : b ≤ 3*b))
  unfold fee encodeMat
  omega

def binaryDet (xs : List κ) (b : ℕ) (A : Words κ) : Output :=
  let t := fill xs A
  let z := eliminate xs b xs t.1
  (z.1,z.2 + t.2 * fee b)

variable [Fintype κ]

theorem binaryDet_spec {xs : List κ} (all : ∀ j, j ∈ xs) {D b : ℕ}
    (hd : 0 < D) (le : D ≤ 2^b) (A : Mat κ) (small : ∀ j k, Cell D b (A j k)) :
    let w := detBits (Fintype.card κ) b
    binaryDet xs w (encodeMat A) = (word A.det,(LP.Elim.measure xs A).2 * fee w) := by
  have path := during all hd le A small
  rw [table_eq all] at path
  have ans : LP.Elim.run xs xs A = A.det := LP.Elim.run_spec all _ _ (fun j hj => (hj (all j)).elim)
  simp only [binaryDet,fill_eq all,fill_size,eliminate_spec all _ _ _ path,ans,
    LP.Elim.measure,table_eq all,table_size,add_mul]

#print axioms eliminate_spec
#print axioms fees
#print axioms binaryDet_spec
#guard (binaryDet (List.finRange 2) 6
  (encodeMat (!![0,2; 3,1] : Mat (Fin 2)))).1 == (-6,1)
#guard (binaryDet (List.finRange 2) 6
  (encodeMat (!![2,3; 1,4] : Mat (Fin 2)))).1 == (5,1)
#guard (binaryDet (List.finRange 2) 6
  (encodeMat (!![1,2; 2,4] : Mat (Fin 2)))).1 == (0,1)
end CorrelationClustering.Astra.Exec.Bits

namespace CorrelationClustering.Astra.Exec
open LP

theorem fee_mono {a b : ℕ} (h : a ≤ b) : Bits.fee a ≤ Bits.fee b := by
  unfold Bits.fee Bits.scalarFee
  gcongr

/-- Weight every elimination charge by the worst-case scalar fee.
Memory access and work outside determinant evaluation are separate. -/
theorem pivot_arithmetic {V : Type*} [DecidableEq V] (xs : List V) (pos neg : V → Finset V)
    (r : ℕ) :
    let N := xs.length+524288
    (∑ b ∈ Finset.range (xs.length+1), pivotCost xs r (rows xs pos neg b r)) *
      Bits.fee (N^(720*r+3600)) ≤ N^(2200*r+10972) := by
  intro N
  have two : 2 ≤ N := by unfold N; omega
  have three := Rate.small (show 3 ≤ N by unfold N; omega)
  have c := Rate.small (show 512 ≤ N by unfold N; omega)
  have one : 1 ≤ N^0 := by simp
  have w : N^(720*r+3600) ≤ N^(720*r+3600) := le_rfl
  have fee := Rate.plus two (Rate.plus two
    (Rate.times three (Rate.times c (Rate.raise (Rate.plus two (Rate.times three w) one) 3)))
    (Rate.plus two w one)) one
  exact (Rate.times (pivot_all xs pos neg r) fee).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms pivot_arithmetic
end CorrelationClustering.Astra.Exec
