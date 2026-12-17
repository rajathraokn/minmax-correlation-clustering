import CorrelationClustering.AstraNatRate
import CorrelationClustering.AstraGrid

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
open Code

abbrev Term := ℕ × ℕ × ℕ
abbrev Form := Code × Code × Code

def value (x : Term) : ℚ := x.1 - (x.2.1 : ℚ)/x.2.2
def num (x : Term) := if x.2.2 = 0 then 0 else x.2.1
def den (x : Term) := if x.2.2 = 0 then 1 else x.2.2

theorem den_pos (x : Term) : 0 < den x := by unfold den; split <;> omega

theorem value_eq (x : Term) : value x = x.1 - (num x : ℚ)/den x := by
  by_cases h : x.2.2 = 0 <;> simp [value,num,den,h]

/-- Store the sum as a difference of two natural numerators over a
shared positive denominator. Zero divisors use Lean's total division. -/
def form : List Term → Form
  | [] => (lit 0,lit 0,lit 1)
  | x::xs =>
    let t := form xs
    let d := lit (den x)
    ((lit x.1*t.2.2+t.1)*d,lit (num x)*t.2.2+t.2.1*d,t.2.2*d)

theorem form_spec (xs : List Term) :
    let t := form xs
    0 < t.2.2.val ∧
    (xs.map value).sum = ((t.1.val : ℚ)-t.2.1.val)/t.2.2.val := by
  induction xs with
  | nil => simp [form]
  | cons x xs ih =>
    obtain ⟨p,h⟩ := ih
    have d := den_pos x
    simp only [form,eval_mul,eval_add,eval_lit,List.map_cons,List.sum_cons,h,value_eq]
    refine ⟨Nat.mul_pos p d,?_⟩
    push_cast
    field_simp
    ring

def check (xs : List Term) :=
  let t := form xs
  let a := t.1.run
  let b := t.2.1.run
  let w := max a.1.size b.1.size
  (compareLE w a.1 b.1 0,a.2+b.2+3*w+8*xs.length+2)

theorem check_eq (xs : List Term) :
    (check xs).1 = decide ((xs.map value).sum ≤ 0) := by
  obtain ⟨p,h⟩ := form_spec xs
  have cmp (a b : ℕ) : compareLE (max a.size b.size) a b 0 = decide (a ≤ b) := by
    rw [compare_spec _ _ _ 0 (Nat.size_le.mp (le_max_left _ _))
      (Nat.size_le.mp (le_max_right _ _)) (by decide),add_zero]
  simp only [check,cmp,(Code.run_spec _ le_rfl).1,h]
  apply decide_eq_decide.mpr
  rw [div_le_iff₀ (by positivity),zero_mul,sub_nonpos]
  norm_cast

#print axioms form_spec
#print axioms check_eq
end CorrelationClustering.Astra.Exec.Bits.Ratio
