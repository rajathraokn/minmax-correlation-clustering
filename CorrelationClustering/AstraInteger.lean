import CorrelationClustering.AstraAccess

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {n r : ℕ}

namespace Prepared

/-- Each sparse term reads a clipped numerator, multiplies and adds.
There is no rational arithmetic during verification. -/
def dot (p : Prepared V) : List (ℤ × Col V) → ℤ × ℕ
  | [] => (0,0)
  | (a,c)::ts =>
    let z := p.num c
    let u := p.dot ts
    (a*z.1 + u.1,z.2+2+u.2)

theorem dot_eq (p : Prepared V) (ts : List (ℤ × Col V)) :
    ((p.dot ts).1 : ℚ) / p.den = (ts.map (fun t => (t.1 : ℚ) * p.rat t.2)).sum := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    obtain ⟨a,c⟩ := t
    simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,ih,List.map_cons,
      List.sum_cons,rat,mul_div_assoc]

theorem dot_cost (p : Prepared V) (ok : Ready n r p) (ts : List (ℤ × Col V)) :
    (p.dot ts).2 ≤ ts.length*(accessCap n r+2) := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    obtain ⟨a,c⟩ := t
    have le := (ok.access c).2
    rw [dot,List.length_cons,Nat.succ_mul]
    dsimp only
    omega

/-- Includes single products, repeated terms and arbitrary sublists, so it
also bounds every intermediate accumulator on an unsuccessful attempt. -/
theorem dot_bound (p : Prepared V) (ok : Ready n r p) (ts : List (ℤ × Col V))
    (small : ∀ t ∈ ts, t.1.natAbs ≤ n+1) :
    (p.dot ts).1.natAbs ≤ ts.length*((n+1)*p.den) := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    obtain ⟨a,c⟩ := t
    have h : a.natAbs ≤ n+1 := small _ List.mem_cons_self
    have tail := ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
    rw [dot,List.length_cons,Nat.succ_mul,Nat.add_comm (ts.length * _)]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add _ tail
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul h (ok.access c).1

def verify (p : Prepared V) : List (Row V) → Bool × ℕ
  | [] => (true,0)
  | row::rs =>
    let v := p.dot row.terms
    let z := p.verify rs
    (decide (v.1 ≤ row.bound*p.den) && z.1,v.2+2+z.2)

theorem verify_spec (p : Prepared V) (ok : Ready n r p) (rs : List (Row V)) :
    (p.verify rs).1 = check p.rat rs ∧
    (p.verify rs).2 ≤ entries rs*(accessCap n r+2) := by
  induction rs with
  | nil => simp [verify,check,entries]
  | cons row rs ih =>
    have hd : (0 : ℚ) < p.den := by exact_mod_cast ok.1
    have eq : ((p.dot row.terms).1 ≤ row.bound*p.den) ↔
        ((p.dot row.terms).1 : ℚ) / p.den ≤ row.bound := by
      rw [div_le_iff₀ hd]
      norm_cast
    constructor
    · simp only [verify,check,List.all_cons,← dot_eq,← eq,ih.1]
    · have h := p.dot_cost ok row.terms
      have tail := ih.2
      rw [show entries (row::rs) = (row.terms.length+1) + entries rs by simp [entries],
        Nat.add_mul,Nat.succ_mul,verify]
      dsimp only
      omega

theorem verify_width (p : Prepared V) (ok : Ready n r p) (rs : List (Row V))
    (sm : Small n r rs) (row : Row V) (hr : row ∈ rs)
    (ts : List (ℤ × Col V)) (sub : ts.Sublist row.terms) :
    (p.dot ts).1.natAbs ≤ (n+3)*((n+1)*2^bitBound n r) ∧
    (row.bound*(p.den : ℤ)).natAbs ≤ (n+1)*2^bitBound n r := by
  obtain ⟨len,b,terms⟩ := sm row hr
  constructor
  · exact (p.dot_bound ok ts (fun t ht => (terms t (sub.subset ht)).1)).trans
      (Nat.mul_le_mul (sub.length_le.trans len) (Nat.mul_le_mul_left _ ok.2.1))
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul b ok.2.1

#print axioms dot_bound
#print axioms verify_spec
#print axioms verify_width
end Prepared
end CorrelationClustering.Astra.Exec
