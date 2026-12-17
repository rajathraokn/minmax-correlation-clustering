import CorrelationClustering.AstraDeviceTrunkMatrix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Greedy list invariant proposed by Claude Fable 5.2 at medium effort. -/
def trunkScan (p : Fin n → Fin n → Bool) : List (Fin n) → Finset (Fin n)
  | [] => ∅
  | x :: xs =>
    let s := trunkScan p xs
    if ∃ y ∈ s, p x y = true then s else insert x s

def trunkStep (r : ℕ → ℕ → Bool) (a : List ℕ) (x : ℕ) : List ℕ :=
  if a.any (r x) then a else x :: a
theorem trunk_step (p : Fin n → Fin n → Bool) (r : ℕ → ℕ → Bool)
    (h : ∀ x y : Fin n, r x.val y.val = p x y) (x : Fin n)
    (s : Finset (Fin n)) (A : List ℕ) (m : ℕ)
    (h1 : A.toFinset = s.image Fin.val) (h2 : A.length ≤ m) :
    (trunkStep r A x.val).toFinset
        = (if ∃ y ∈ s, p x y = true then s else insert x s).image Fin.val
      ∧ (trunkStep r A x.val).length ≤ m + 1 := by
  have key : A.any (r x.val) = true ↔ ∃ y ∈ s, p x y = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨z, hz, hr⟩
      have hz' : z ∈ s.image Fin.val := by
        rw [← h1]; exact List.mem_toFinset.mpr hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      exact ⟨y, hy, by rw [← h]; exact hr⟩
    · rintro ⟨y, hy, hp⟩
      refine ⟨y.val, ?_, by rw [h]; exact hp⟩
      apply List.mem_toFinset.mp
      rw [h1]
      exact Finset.mem_image_of_mem _ hy
  by_cases hc : ∃ y ∈ s, p x y = true
  · rw [if_pos hc]
    have e1 : trunkStep r A x.val = A := by
      unfold trunkStep; exact if_pos (key.mpr hc)
    rw [e1]
    exact ⟨h1, Nat.le_succ_of_le h2⟩
  · rw [if_neg hc]
    have e1 : trunkStep r A x.val = x.val :: A := by
      unfold trunkStep; exact if_neg (fun hk => hc (key.mp hk))
    rw [e1]
    refine ⟨?_, Nat.succ_le_succ h2⟩
    rw [List.toFinset_cons, h1, Finset.image_insert]

theorem trunk_aux (p : Fin n → Fin n → Bool) (r : ℕ → ℕ → Bool)
    (h : ∀ x y : Fin n, r x.val y.val = p x y) (xs : List (Fin n)) :
    ((xs.map Fin.val).foldr (fun x a => trunkStep r a x) []).toFinset
        = (trunkScan p xs).image Fin.val
      ∧ ((xs.map Fin.val).foldr (fun x a => trunkStep r a x) []).length ≤ xs.length := by
  induction xs with
  | nil => simp [trunkScan]
  | cons x xs ih => exact trunk_step p r h x (trunkScan p xs) _ _ ih.1 ih.2

theorem trunk_correct (p : Fin n → Fin n → Bool) (r : ℕ → ℕ → Bool)
    (h : ∀ x y : Fin n, r x.val y.val = p x y) (xs : List (Fin n)) :
    let a := (xs.map Fin.val).reverse.foldl (trunkStep r) []
    a.toFinset = (trunkScan p xs).image Fin.val ∧ a.length ≤ xs.length := by
  dsimp only
  rw [List.foldl_reverse]
  exact trunk_aux p r h xs

#print axioms trunk_step
#print axioms trunk_aux
#print axioms trunk_correct
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
