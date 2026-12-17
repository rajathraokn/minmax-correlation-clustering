import CorrelationClustering.AstraDenseCluster

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {V : Type*} [DecidableEq V]

def sameInt (w : ℕ) (u v : ℤ) : Bool :=
  (polarity u == polarity v) && compareLE w u.natAbs v.natAbs 0 &&
    compareLE w v.natAbs u.natAbs 0

theorem sameInt_spec {w : ℕ} {u v : ℤ} (hu : u.natAbs ≤ w) (hv : v.natAbs ≤ w) :
    sameInt w u v = decide (u = v) := by
  have a := hu.trans_lt Nat.lt_two_pow_self
  have b := hv.trans_lt Nat.lt_two_pow_self
  apply Bool.eq_iff_iff.mpr
  simp only [sameInt,polarity,compare_spec w _ _ 0 a b (by decide),
    compare_spec w _ _ 0 b a (by decide),add_zero,Bool.and_eq_true,beq_iff_eq,
    decide_eq_decide,decide_eq_true_eq]
  omega

def intFee (w : ℕ) := w+w+3

def termsTest (w : ℕ) : List (ℤ × Col V) → List (ℤ × Col V) → Bool × ℕ
  | [], [] => (true,1)
  | (u,i)::xs, (v,j)::ys =>
    let a := colTest i j
    let b := termsTest w xs ys
    (sameInt w u v && a.1 && b.1,b.2+(intFee w+a.2+1))
  | _, _ => (false,1)

def termLimit (r w : ℕ) (ts : List (ℤ × Col V)) :=
  ∀ t ∈ ts, t.1.natAbs ≤ w ∧ t.2.1.length ≤ r

def pairFee (r w : ℕ) := intFee w+(5*r+6)+1

theorem termsTest_spec {r w : ℕ} {xs ys : List (ℤ × Col V)}
    (a : termLimit r w xs) (b : termLimit r w ys) :
    (termsTest w xs ys).1 = decide (xs = ys) ∧
    (termsTest w xs ys).2 ≤ xs.length * pairFee r w + 1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [termsTest]
  | cons x xs ih =>
    cases ys with
    | nil => simp [termsTest]
    | cons y ys =>
      obtain ⟨u,i⟩ := x
      obtain ⟨v,j⟩ := y
      obtain ⟨hu,hi⟩ := a _ List.mem_cons_self
      have hv := (b _ List.mem_cons_self).1
      obtain ⟨t,c⟩ := ih (ys := ys)
        (fun z hz => a z (List.mem_cons_of_mem _ hz))
        (fun z hz => b z (List.mem_cons_of_mem _ hz))
      obtain ⟨e,l⟩ := colTest_spec i j
      have pay : (colTest i j).2 ≤ 5*r+6 :=
        l.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
      simp only [termsTest,sameInt_spec hu hv,e,t,List.length_cons,Nat.succ_mul]
      constructor
      · apply Bool.eq_iff_iff.mpr
        simp
      · unfold pairFee at *
        omega

def rowFeeKey (n r : ℕ) := (n+3)*pairFee r (n+1)+1+intFee (n+1)

def rowKey {rs : List (Row V)} (n : ℕ) (x y : Ids rs) :=
  let t := termsTest (n+1) x.1.terms y.1.terms
  (t.1 && sameInt (n+1) x.1.bound y.1.bound,t.2+intFee (n+1))

theorem rowKey_spec {rs : List (Row V)} {n r : ℕ} (sm : Small n r rs) :
    KeyCost (rowKey (rs := rs) n) (rowFeeKey n r) := by
  intro x y
  obtain ⟨len,hx,lx⟩ := sm x.1 (List.mem_toFinset.mp x.2)
  obtain ⟨_,hy,ly⟩ := sm y.1 (List.mem_toFinset.mp y.2)
  obtain ⟨eq,le⟩ := termsTest_spec (r := r) (w := n+1) (xs := x.1.terms) (ys := y.1.terms) lx ly
  simp only [rowKey,eq,sameInt_spec hx hy]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Subtype.ext_iff]
    cases x with
    | mk x _ => cases y with
      | mk y _ => cases x; cases y; simp
  · exact Nat.add_le_add_right (le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)) _

#print axioms sameInt_spec
#print axioms termsTest_spec
#print axioms rowKey_spec
end CorrelationClustering.Astra.Exec.Bits
