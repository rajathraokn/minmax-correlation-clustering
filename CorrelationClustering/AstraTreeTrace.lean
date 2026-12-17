import CorrelationClustering.AstraTreeCompare

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def meterMerge {α : Type*} (cmp : α → α → Bool × ℕ) :
    List α → List α → (List α × ℕ) × ℕ
  | [], ys => ((ys,0),0)
  | x::xs, [] => ((x::xs,0),0)
  | x::xs, y::ys =>
    let z := cmp x y
    if z.1 then
      let a := meterMerge cmp xs (y::ys)
      ((x::a.1.1,a.1.2+1),z.2+a.2)
    else
      let a := meterMerge cmp (x::xs) ys
      ((y::a.1.1,a.1.2+1),z.2+a.2)

theorem meterMerge_spec {α : Type*} (cmp : α → α → Bool × ℕ)
    (C : ℕ) (h : ∀ i j, (cmp i j).2 ≤ C) (xs ys : List α) :
    let a := meterMerge cmp xs ys
    a.1 = mergeCount (fun i j => (cmp i j).1) xs ys ∧ a.2 ≤ a.1.2*C := by
  induction xs generalizing ys with
  | nil => simp [meterMerge,mergeCount]
  | cons x xs ih =>
    induction ys with
    | nil => simp [meterMerge,mergeCount]
    | cons y ys inner =>
      rw [meterMerge,mergeCount]
      split
      · obtain ⟨eq,u⟩ := ih (y::ys)
        exact ⟨by simp only [eq],by rw [Nat.succ_mul,Nat.add_comm (_*C)]; exact Nat.add_le_add (h x y) u⟩
      · exact ⟨by simp only [inner.1],by rw [Nat.succ_mul,Nat.add_comm (_*C)]; exact Nat.add_le_add (h x y) inner.2⟩

open List.MergeSort.Internal

def meterSort {α : Type*} (cmp : α → α → Bool × ℕ) : ℕ → List α → (List α × ℕ) × ℕ
  | 0, xs => ((xs,0),0)
  | _+1, [] => (([],0),0)
  | _+1, [x] => (([x],0),0)
  | k+1, x::y::xs =>
    let halves := splitInTwo ⟨x::y::xs,rfl⟩
    let l := meterSort cmp k halves.1.1
    let r := meterSort cmp k halves.2.1
    let t := meterMerge cmp l.1.1 r.1.1
    ((t.1.1,l.1.2+r.1.2+3*t.1.2+(x::y::xs).length),l.2+r.2+t.2)

theorem meterSort_spec {α : Type*} (cmp : α → α → Bool × ℕ)
    (C : ℕ) (h : ∀ i j, (cmp i j).2 ≤ C) (k : ℕ) (ls : List α) :
    let a := meterSort cmp k ls
    a.1 = sortCount (fun i j => (cmp i j).1) k ls ∧ a.2 ≤ a.1.2*C := by
  induction k generalizing ls with
  | zero => simp [meterSort,sortCount]
  | succ k ih =>
    match ls with
    | [] => simp [meterSort,sortCount]
    | [x] => simp [meterSort,sortCount]
    | x::y::xs =>
      let halves := splitInTwo ⟨x::y::xs,rfl⟩
      obtain ⟨a,u⟩ := ih halves.1.1
      obtain ⟨b,v⟩ := ih halves.2.1
      obtain ⟨e,w⟩ := meterMerge_spec cmp C h (meterSort cmp k halves.1.1).1.1
        (meterSort cmp k halves.2.1).1.1
      dsimp only [meterSort,sortCount]
      constructor
      · unfold halves at a b e
        simp only [e]
        simp only [a,b]
      · apply (Nat.add_le_add (Nat.add_le_add u v) w).trans
        rw [← Nat.add_mul,← Nat.add_mul]
        apply Nat.mul_le_mul_right
        unfold halves
        omega

def meterTree {V : Type*} [DecidableEq V] (xs : List V) (d : V → V → ℚ) (qs : List V) :=
  let ps := qs.product qs
  let sorted := meterSort (fun a b : V × V =>
    let z := leRat (d a.1 a.2) (d b.1 b.2)
    (z.1.1,z.2)) ps.length ps
  let out := sweep xs sorted.1.1 ∅ id
  ((out.1,sorted.1.2 + out.2),sorted.2)

theorem meterTree_spec {V : Type*} [DecidableEq V] {xs : List V} (all : ∀ i, i ∈ xs)
    (d : V → V → ℚ) (m k Z : ℕ) (qs : List V) :
    let a := meterTree xs d qs
    a.1 = binaryTree xs d qs ∧ a.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  obtain ⟨e,b⟩ := meterSort_spec
    (fun a b : V × V =>
      let z := leRat (d a.1 a.2) (d b.1 b.2)
      (z.1.1,z.2)) ((room xs d m k Z)^4)
    (fun a b => room_compare all d m k Z a.1 a.2 b.1 b.2)
    (qs.product qs).length (qs.product qs)
  constructor
  · simp only [meterTree,e,binaryTree]
  · exact b.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

#print axioms meterMerge_spec
#print axioms meterSort_spec
#print axioms meterTree_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
