import CorrelationClustering.AstraMixCell

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits.Radial
variable {V : Type*}

def fold (d : V → V → ℚ) (get : Sym2 V → ℚ × ℕ) : List (Sym2 V) → ℚ × ℕ
  | [] => (0,0)
  | p :: ps =>
    let z := get p
    let u := prob d p
    let t := field true z.1 u.1
    let rest := fold d get ps
    let a := field false t.1 rest.1
    (a.1,rest.2+(z.2+u.2+t.2+a.2))

variable [DecidableEq V] {n r s A : ℕ} {w : Col V → ℚ} {qs : List V}

theorem fold_eq (w : Col V → ℚ) (get : Sym2 V → ℚ × ℕ)
    (ps : List (Sym2 V)) (nd : ps.Nodup) :
    (fold (distance w) get ps).1 = ∑ p ∈ ps.toFinset, (get p).1 / probability w p := by
  induction ps with
  | nil => simp [fold]
  | cons p ps ih =>
    obtain ⟨nm,tail⟩ := List.nodup_cons.mp nd
    simp [fold,field_eq,prob_eq,ih tail,Finset.sum_insert (by simpa using nm : p ∉ ps.toFinset)]

theorem fold_cost (safe : SafeState n r s w) (get : Sym2 V → ℚ × ℕ)
    (cost : ∀ p, (get p).2 ≤ A) (small : ∀ p, Width (mixBits n r) (get p).1)
    (subsums : ∀ P ⊆ tree w qs,
      Width (mixBits n r) (∑ p ∈ P, (get p).1 / probability w p))
    (ps : List (Sym2 V)) (nd : ps.Nodup) (sub : ps.toFinset ⊆ tree w qs) :
    (fold (distance w) get ps).2 ≤ ps.length * (A+3*unitCost (mixBits n r)) := by
  induction ps with
  | nil => simp [fold]
  | cons p ps ih =>
    obtain ⟨nm,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.insert_subset_iff] at sub
    have t := subsums ps.toFinset sub.2
    rw [← fold_eq w get ps tail] at t
    have u := subsums {p} (Finset.singleton_subset_iff.mpr sub.1)
    rw [Finset.sum_singleton] at u
    obtain ⟨pr,cp⟩ := prob_spec safe p
    rw [← prob_eq w p] at pr u
    have div := field_cost true (small p) pr
    have q : Width (mixBits n r) (field true (get p).1 (prob (distance w) p).1).1 := by
      rw [field_eq]; exact u
    have add := field_cost false q t
    rw [fold,List.length_cons,Nat.succ_mul ps.length]
    have tot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cost p) cp) div) add
    have eq (b : ℕ) : A + b + b + b = A + 3*b := by omega
    unfold unitCost at tot
    rw [eq] at tot
    exact Nat.add_le_add (ih tail sub.2) tot

#print axioms fold_cost
end CorrelationClustering.Astra.Exec.Mix
