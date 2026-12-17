import CorrelationClustering.AstraMixTraffic

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

/-- The more detailed meter returns exactly the same data within twice the cost. -/
def WithinTwice {α : Type*} (p q : α × ℕ) := p.1 = q.1 ∧ p.2 ≤ 2*q.2

def withBits (get : Fin n → Fin n → ℚ × ℕ) (i j : Fin n) :=
  ((get i j).1, readBits (get i j))

theorem twiceSum {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ i, f i ≤ 2*g i) : (xs.map f).sum ≤ 2*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (h i) ih

#print axioms twiceSum
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceSelect {V : Type*} [DecidableEq V] (xs : List V) (U : Finset V)
    {p q : V → Bool × ℕ} (h : ∀ i, WithinTwice (p i) (q i)) :
    WithinTwice (meterSelect xs U p) (meterSelect xs U q) := by
  constructor
  · have walk (ys : List V) :
        (((ys.map (fun x => (x,p x))).filter fun r => r.2.1).map Prod.fst) =
        (((ys.map (fun x => (x,q x))).filter fun r => r.2.1).map Prod.fst) := by
      induction ys with
      | nil => rfl
      | cons x ys ih =>
        simp only [List.map_cons,List.filter_cons,(h x).1]
        split <;> simp only [List.map_cons,ih]
    exact congrArg List.toFinset (walk _)
  · simp only [meterSelect,List.map_map,Function.comp_def]
    exact twiceSum _ _ _ (fun i => (h i).2)

#print axioms twiceSelect
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceMemo {V A : Type*} [DecidableEq V] (xs : List V) (fallback : V → A)
    {p q : V → A × ℕ} (h : ∀ i, WithinTwice (p i) (q i)) :
    WithinTwice (meterMemo xs p fallback) (meterMemo xs q fallback) := by
  simp only [WithinTwice,meterMemo,List.map_map,Function.comp_def,fun i => (h i).1]
  exact ⟨trivial,twiceSum _ _ _ (fun i => (h i).2)⟩

#print axioms twiceMemo
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceFirst {V : Type*} {p q : V → Bool × ℕ} (h : ∀ i, WithinTwice (p i) (q i))
    (xs : List V) : WithinTwice (meterFirst p xs) (meterFirst q xs) := by
  induction xs with
  | nil => simp [WithinTwice,meterFirst]
  | cons x xs ih =>
    simp only [meterFirst,(h x).1]
    split
    · exact ⟨rfl,(h x).2⟩
    · exact ⟨ih.1,by dsimp only; rw [mul_add]; exact Nat.add_le_add (h x).2 ih.2⟩

#print axioms twiceFirst
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceScan {V : Type*} {p q : V → (Bool × ℕ) × ℕ}
    (h : ∀ i, WithinTwice (p i) (q i)) (xs : List V) :
    WithinTwice (meterScan p xs) (meterScan q xs) := by
  induction xs with
  | nil => simp [WithinTwice,meterScan]
  | cons x xs ih =>
    simp only [meterScan,(h x).1]
    split
    · exact ⟨rfl,(h x).2⟩
    · exact ⟨by simp only [ih.1],by dsimp only; rw [mul_add]; exact Nat.add_le_add (h x).2 ih.2⟩

#print axioms twiceScan
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceMerge {V : Type*} {p q : V → V → Bool × ℕ}
    (h : ∀ i j, WithinTwice (p i j) (q i j)) (xs ys : List V) :
    WithinTwice (meterMerge p xs ys) (meterMerge q xs ys) := by
  induction xs generalizing ys with
  | nil => simp [WithinTwice,meterMerge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [WithinTwice,meterMerge]
    | cons y ys inner =>
      simp only [meterMerge,(h x y).1]
      split
      · have a := ih (y::ys)
        exact ⟨by simp only [a.1],by dsimp only; rw [mul_add]; exact Nat.add_le_add (h x y).2 a.2⟩
      · exact ⟨by simp only [inner.1],by dsimp only; rw [mul_add]; exact Nat.add_le_add (h x y).2 inner.2⟩

#print axioms twiceMerge
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

open List.MergeSort.Internal

theorem twiceSort {V : Type*} {p q : V → V → Bool × ℕ}
    (h : ∀ i j, WithinTwice (p i j) (q i j)) (k : ℕ) (xs : List V) :
    WithinTwice (meterSort p k xs) (meterSort q k xs) := by
  induction k generalizing xs with
  | zero => simp [WithinTwice,meterSort]
  | succ k ih =>
    match xs with
    | [] | [_] => simp [WithinTwice,meterSort]
    | x::y::xs =>
      let halves := splitInTwo ⟨x::y::xs,rfl⟩
      have l := ih halves.1.1
      have r := ih halves.2.1
      have t := twiceMerge h (meterSort q k halves.1.1).1.1 (meterSort q k halves.2.1).1.1
      dsimp only [halves] at l r t
      simp only [WithinTwice,meterSort,l.1,r.1,t.1,mul_add]
      exact ⟨trivial,Nat.add_le_add (Nat.add_le_add l.2 r.2) t.2⟩

#print axioms twiceSort
end CorrelationClustering.Astra.Exec.Bits.Radial
