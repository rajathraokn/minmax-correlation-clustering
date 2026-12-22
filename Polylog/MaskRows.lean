import Polylog.Rename
import Polylog.Form

/-! Block zero is an upper bound on the scaled queries, block one
contains the masked excesses. No metric rows for the shared array. -/
namespace Polylog.Shared.LP
open Finset Aff
variable {V J : Type} (A : Form V J) (Y : Finset V)

structure Slack (t : Matrix V) : Prop where
  box : ∀ u v, 0 ≤ t u v ∧ t u v ≤ 1
  pay : Positive A.G A.B Y 1 t
  trial : Trial A.T A.E A.b A.d t

def excess (u v : V) : Aff V :=
  if A.d u v ≤ 2*A.E then (entry 0 u v).sub (lit (3*A.E)) else lit 0

def costRows (u v : V) : Rows V :=
  leRow (lit 0) (entry 1 u v) ++ leRow (excess A u v) (entry 1 u v)

@[simp] theorem cost_iff (z : Memory V) (u v : V) :
    sat z (costRows A u v) ↔ fee A.E (A.d u v) ((z 0).x u v) ≤ (z 1).x u v := by
  by_cases h : A.d u v ≤ 2*A.E
  · simp [costRows,excess,fee,h,max_le_iff,and_comm]
  · simp [costRows,excess,fee,h]

variable [LinearOrder V] [Fintype V]

def header : Rows V :=
  (each univ fun u => each univ fun v =>
    leRow (lit 0) (entry 0 u v) ++ leRow (entry 0 u v) (lit 1)) ++
  (each Y fun u =>
    leRow (Aff.total Y fun v => times (A.G.pos u v) (entry 0 u v)) (lit A.B)) ++
  (each A.T fun u => each A.T fun v => costRows A u v) ++
  leRow (Aff.total A.T fun u => Aff.total A.T fun v => entry 1 u v)
    (lit (A.b^2*A.E/100))

theorem header_iff (z : Memory V) : sat z (header A Y) ↔
    (∀ u v, 0 ≤ (z 0).x u v ∧ (z 0).x u v ≤ 1) ∧ Positive A.G A.B Y 1 (z 0).x ∧
    (∀ u ∈ A.T, ∀ v ∈ A.T, fee A.E (A.d u v) ((z 0).x u v) ≤ (z 1).x u v) ∧
    (∑ u ∈ A.T, ∑ v ∈ A.T, (z 1).x u v) ≤ A.b^2*A.E/100 := by
  simp only [header,sat_append,sat_each,mem_univ,true_implies,sat_le,
    eval_lit,eval_entry,eval_total,eval_times,cost_iff,Positive,one_mul,and_assoc]

theorem header_read {z : Memory V} (h : sat z (header A Y)) : Slack A Y (z 0).x := by
  obtain ⟨box,pay,link,sum⟩ := (header_iff A Y z).mp h
  exact ⟨box,pay,(sum_le_sum fun u hu => sum_le_sum (link u hu)).trans sum⟩

def excesses (t : Matrix V) : Matrix V := fun u v => fee A.E (A.d u v) (t u v)

theorem header_write {t : Matrix V} (h : Slack A Y t) {z : Memory V}
    (a : (z 0).x = t) (b : (z 1).x = excesses A t) : sat z (header A Y) := by
  rw [header_iff,a,b]
  exact ⟨h.box,h.pay,fun _ _ _ _ => le_rfl,h.trial⟩

end Polylog.Shared.LP
