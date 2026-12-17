import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CorrelationClustering.Astra.Exec
variable {α : Type*}

/-- Return the merge and the number of comparator calls. -/
def mergeCount (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys,0)
  | x :: xs, [] => (x :: xs,0)
  | x :: xs, y :: ys =>
    if le x y then
      let tail := mergeCount le xs (y :: ys)
      (x :: tail.1,tail.2+1)
    else
      let tail := mergeCount le (x :: xs) ys
      (y :: tail.1,tail.2+1)

theorem mergeCount_spec (le : α → α → Bool) (xs ys : List α) :
    (mergeCount le xs ys).1 = List.merge xs ys le ∧
    (mergeCount le xs ys).2 ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeCount]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeCount]
    | cons y ys inner =>
      rw [mergeCount,List.merge]
      split
      · obtain ⟨eq,h⟩ := ih (y :: ys)
        exact ⟨congrArg (x :: ·) eq,by simp only [List.length_cons] at *; omega⟩
      · exact ⟨congrArg (y :: ·) inner.1,by simp only [List.length_cons] at *; omega⟩

open List.MergeSort.Internal

/-- Stable, including at ties. The fuel is initially the list length.
Charge the entire length for splitting and three units per comparison
for the two matrix queries and the rational comparison. -/
def sortCount (le : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [x] => ([x],0)
  | k+1, x :: y :: xs =>
    let halves := splitInTwo ⟨x :: y :: xs,rfl⟩
    let l := sortCount le k halves.1.1
    let r := sortCount le k halves.2.1
    let m := mergeCount le l.1 r.1
    (m.1,l.2+r.2+3*m.2+(x :: y :: xs).length)

theorem combine (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a^2 + b^2 + a+b ≤ (a+b)^2 := by
  nlinarith [Nat.mul_le_mul_left a hb,Nat.mul_le_mul_left b ha]

theorem sortCount_spec (le : α → α → Bool) (k : ℕ) (xs : List α) (len : xs.length ≤ k) :
    (sortCount le k xs).1 = xs.mergeSort le ∧
    (sortCount le k xs).2 ≤ 4*xs.length^2 := by
  induction k generalizing xs with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h,sortCount]
  | succ k ih =>
    match xs with
    | [] => simp [sortCount]
    | [a] => simp [sortCount]
    | x :: y :: tail =>
      let halves := splitInTwo ⟨x :: y :: tail,rfl⟩
      let a := halves.1.1
      let b := halves.2.1
      have ha : a.length = (tail.length + 2 + 1)/2 := halves.1.2
      have hb : b.length = (tail.length + 2)/2 := halves.2.2
      have sum : (x :: y :: tail).length = a.length+b.length := by simp; omega
      simp only [List.length_cons] at len
      obtain ⟨l,lc⟩ := ih a (by omega)
      obtain ⟨r,rc⟩ := ih b (by omega)
      have join := mergeCount_spec le (sortCount le k a).1 (sortCount le k b).1
      have bound := join.2.trans (le_of_eq (show (sortCount le k a).1.length + (sortCount le k b).1.length = a.length + b.length by rw [l,r,List.length_mergeSort,List.length_mergeSort]))
      rw [sortCount,List.mergeSort]
      refine ⟨join.1.trans (congrArg₂ (fun u v => List.merge u v le) l r),?_⟩
      change (sortCount le k a).2 + (sortCount le k b).2 +
        3*(mergeCount le (sortCount le k a).1 (sortCount le k b).1).2 +
        (x :: y :: tail).length ≤ _
      rw [sum]
      have h := combine a.length b.length (by omega) (by omega)
      omega

#print axioms sortCount_spec
end CorrelationClustering.Astra.Exec
