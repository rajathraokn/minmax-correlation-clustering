import CorrelationClustering.AstraDeviceDenseCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def denseTree (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → List ℕ
  | 0, _, _, _, _ => []
  | r+1, S, K, Z, w =>
    let xs := List.finRange n
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    (denseCap k K Z n (denseRows w) ::
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => denseTree B k r P p.2.1 p.2.1 w)).flatten) ++
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        denseTree B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else [])

set_option maxHeartbeats 1600000 in
theorem dense_tree (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n))
    (hk : K ≤ n+Z) :
    (denseTree B k s S K Z w).sum ≤
      (indexedExecute (List.finRange n) B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [denseTree]
  | succ r ih =>
    rw [denseTree,List.sum_append,List.sum_cons,List.sum_flatten,indexedExecute]
    simp only [List.map_map,Function.comp_def,apply_ite List.sum,List.sum_nil]
    have left := dense_cap w k K Z hk
    rw [← one_mul (indexedLayer ..).1.2]
    apply layer_scale
    · intro g c
      simp only [radixSize] at left
      simp only [one_mul,reserve]
      omega
    · intro P
      rw [one_mul]
      exact ih P _ _ w (Nat.le_add_left _ _)
    · rw [one_mul]
      apply le_trans _ (Nat.le_add_right _ _)
      apply ih
      exact (Finset.card_le_univ _).trans (by simp)

theorem dense_batch (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n))
    (hk : K ≤ n+Z) (price : ℕ → ℕ) (mono : Monotone price) :
    let E := (Mix.execute (List.finRange n) B k s S K Z w).2
    ((denseTree B k s S K Z w).map price).sum ≤ E * price E := by
  intro E
  have bound : (denseTree B k s S K Z w).sum ≤ E := by
    have h := dense_tree B k s S K Z w hk
    rwa [indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
      B k s S K Z w (by simpa using hk)] at h
  have pos : ∀ a ∈ denseTree B k s S K Z w, 0 < a := by
    clear bound E
    induction s generalizing S K Z w with
    | zero => simp [denseTree]
    | succ r ih =>
      rw [denseTree]
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · rcases List.mem_cons.mp h with e | e
        · rw [e]; unfold denseCap flagCap; omega
        obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp e
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w (Nat.le_add_left _ _) a mem
      · split at h
        · exact ih _ _ _ _ ((Finset.card_le_univ _).trans (by simp)) a h
        · simp at h
  have len (xs : List ℕ) (p : ∀ a ∈ xs, 0 < a) : xs.length ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.sum_cons,List.length_cons]
      have h := ih (fun b hb => p b (List.mem_cons_of_mem _ hb))
      have := p a List.mem_cons_self
      omega
  apply le_trans _ (Nat.mul_le_mul_right _ ((len _ pos).trans bound))
  have one (xs : List ℕ) (x : ℕ) (hx : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at hx
    | cons a xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with e | e
      · omega
      · exact (ih e).trans (Nat.le_add_left _ _)
  exact Words.sum_le_length _ price _ (fun a ha => mono ((one _ a ha).trans bound))

#print axioms dense_tree
#print axioms dense_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
