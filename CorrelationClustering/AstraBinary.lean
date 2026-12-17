import CorrelationClustering.AstraBits

namespace CorrelationClustering.Astra.Exec
open LP
namespace Bits

/-- Two unsigned accumulators avoid signed overflow. -/
def splitSum (k : ℕ) : List (ℤ × ℕ) → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | (a,x)::ts =>
    let z := splitSum k ts
    let m := mul k x k a.natAbs
    let sign := decide (a < 0)
    let u := adc k (if sign then 0 else m.1) z.1 0
    let v := adc k (if sign then m.1 else 0) z.2.1 0
    (u.1,v.1,z.2.2 + m.2 + u.2 + v.2 + 1)

def termFee (k : ℕ) := k*(k+k+1)+k+k+1

theorem split_spec (k A D : ℕ) (ts : List (ℤ × ℕ)) (ha : A < 2^k) (hd : D < 2^k)
    (ht : ts.length*(A*D) < 2^k) (sm : ∀ t ∈ ts, t.1.natAbs ≤ A ∧ t.2 ≤ D) :
    let z := splitSum k ts
    (z.1 : ℤ) - z.2.1 = (ts.map (fun t => t.1 * (t.2 : ℤ))).sum ∧
    z.1 ≤ ts.length*(A*D) ∧ z.2.1 ≤ ts.length*(A*D) ∧ z.2.2 ≤ ts.length*termFee k := by
  induction ts with
  | nil => simp [splitSum]
  | cons t ts ih =>
    obtain ⟨a,x⟩ := t
    obtain ⟨ca,cx⟩ : a.natAbs ≤ A ∧ x ≤ D := sm _ List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul] at ht
    obtain ⟨eq,h1,h2,cost⟩ := ih (by omega) (fun u hu => sm u (List.mem_cons_of_mem _ hu))
    obtain ⟨prod,fee⟩ := mul_spec k x (cx.trans_lt hd) k a.natAbs (ca.trans_lt ha)
    have bound := Nat.mul_le_mul ca cx
    have left : (if a < 0 then 0 else a.natAbs*x) < 2^k := by split <;> omega
    have right : (if a < 0 then a.natAbs*x else 0) < 2^k := by split <;> omega
    simp only [splitSum,decide_eq_true_eq,prod,adc_spec k _ _ 0 left (by exact h1.trans_lt (by omega)) (by decide),
      adc_spec k _ _ 0 right (by exact h2.trans_lt (by omega)) (by decide),
      List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,add_zero]
    refine ⟨?_,by split <;> omega,by split <;> omega,?_⟩
    · split
      · next h =>
          have sign : (a.natAbs : ℤ) = -a := by omega
          simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
          rw [sign]
          linarith
      · next h =>
          have sign : (a.natAbs : ℤ) = a := by omega
          simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
          rw [sign]
          linarith
    · unfold termFee at *
      omega

end Bits
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
open LP Bits
variable {V : Type*} [DecidableEq V] {n r : ℕ}

def laneBits (n r : ℕ) := (n+4)*(n+1) + bitBound n r

theorem lanes_fit (n r : ℕ) :
    (n+4)*((n+1)*2^bitBound n r) < 2^laneBits n r := by
  rw [laneBits,pow_add,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

namespace Prepared

def inputs (p : Prepared V) (row : Row V) :=
  (-row.bound,p.den) :: row.terms.map (fun t => (t.1,(p.num t.2).1))

theorem inputs_eq (p : Prepared V) (row : Row V) :
    ((p.inputs row).map (fun t => t.1 * (t.2 : ℤ))).sum =
      -row.bound*p.den + (p.dot row.terms).1 := by
  have aux (ts : List (ℤ × Col V)) :
      (ts.map (fun t => t.1 * ((p.num t.2).1 : ℤ))).sum = (p.dot ts).1 := by
    induction ts with
    | nil => simp [dot]
    | cons t ts ih => cases t; simp [dot,ih]
  simp only [inputs,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,aux]

def binaryRow (p : Prepared V) (k : ℕ) (row : Row V) :=
  let z := splitSum k (p.inputs row)
  (compareLE k z.1 z.2.1 0,z.2.2+k)

theorem binaryRow_spec (p : Prepared V) (ok : Ready n r p) (row : Row V)
    (len : row.terms.length ≤ n+3) (bd : row.bound.natAbs ≤ n+1)
    (co : ∀ t ∈ row.terms, t.1.natAbs ≤ n+1) :
    let k := laneBits n r
    (p.binaryRow k row).1 = decide ((p.dot row.terms).1 ≤ row.bound*p.den) ∧
    (p.binaryRow k row).2 ≤ (row.terms.length+1)*(termFee k + k) := by
  let k := laneBits n r
  let D := 2^bitBound n r
  have cap : (n+4)*((n+1)*D) < 2^k := lanes_fit n r
  have hd : 0 < D := by unfold D; positivity
  have big : (n+1)*D < 2^k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < n+4)) cap
  have width : (p.inputs row).length = row.terms.length+1 := by simp [inputs]
  have lt : (p.inputs row).length*((n+1)*D) < 2^k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) cap
  have sm : ∀ t ∈ p.inputs row, t.1.natAbs ≤ n+1 ∧ t.2 ≤ D := by
    simp only [inputs,List.mem_cons,List.mem_map]
    rintro t (rfl|⟨u,hu,rfl⟩)
    · exact ⟨by simpa using bd,ok.2.1⟩
    exact ⟨co u hu,(ok.access u.2).1.trans ok.2.1⟩
  obtain ⟨eq,a,b,fee⟩ := Bits.split_spec k (n+1) D (p.inputs row)
    ((Nat.le_mul_of_pos_right _ hd).trans_lt big)
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans_lt big) lt sm
  rw [p.inputs_eq row,neg_mul] at eq
  dsimp only [binaryRow]
  rw [compare_spec k _ _ 0 (a.trans_lt lt) (b.trans_lt lt) (by decide),add_zero]
  constructor
  · apply decide_eq_decide.mpr
    omega
  · rw [width] at fee
    rw [Nat.mul_add]
    exact Nat.add_le_add fee (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

#print axioms binaryRow_spec
end Prepared
end CorrelationClustering.Astra.Exec
