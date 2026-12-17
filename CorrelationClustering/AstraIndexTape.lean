import CorrelationClustering.AstraRowTape

namespace CorrelationClustering.Astra.Exec
open LP Face Bits
variable {n r : ℕ} {xs : List (Fin n)} {rs : List (Row (Fin n))}

def indexTape (rs : List (Row (Fin n))) (xs : List (Fin n)) (r : ℕ) :=
  joinFields (framed fun i : Ids rs => rowTape i.val)
    (framed fun j : Vars xs r => colTape j.val)

theorem indexTape_injective (sm : Small n r rs) :
    Function.Injective (indexTape rs xs r) := by
  have a : Prefix (fun i : Ids rs => rowTape i.val) (fun _ => True) := by
    intro x y _ _ u v h
    have fit (z : Ids rs) := sm z.val (List.mem_toFinset.mp z.property)
    obtain ⟨eq,t⟩ := row_prefix x.val y.val
      ⟨(fit x).2.1,fun t l => ((fit x).2.2 t l).1⟩
      ⟨(fit y).2.1,fun t l => ((fit y).2.2 t l).1⟩ u v h
    exact ⟨Subtype.ext eq,t⟩
  have b : Prefix (fun j : Vars xs r => colTape j.val) (fun _ => True) := by
    intro x y _ _ u v h
    obtain ⟨eq,t⟩ := col_prefix _ _ trivial trivial u v h
    exact ⟨Subtype.ext eq,t⟩
  intro u v h
  exact (join_prefix (framed_prefix a) (framed_prefix b) u v (by simp) (by simp) [] []
    (congrArg (fun t => t ++ []) h)).1

theorem indexTape_bound (all : ∀ i, i ∈ xs) (len : xs.length = n)
    (sm : Small n r rs) {H : ℕ} (dim : Dimensions xs r rs H) (hr : r ≤ H)
    (width : n+524288 ≤ H) :
    (indexTape rs xs r (indices rs,keys xs r)).length ≤ H^16 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have v := (vertexFee_le n).trans (Nat.pow_le_pow_left width 2)
  obtain ⟨a,b⟩ := key_fees dim.big (len ▸ dim.nodes : n ≤ H) hr
  have f {α : Type} (ls : List α) (enc : α → Tape) (sz : ls.length ≤ H)
      (cost : ∀ i, (enc i).length ≤ H^12) : (framed enc ls).length ≤ H^15 := by
    have w := framed_length enc ls _ (fun i _ => cost i)
    exact w.trans (Rate.plus two (Rate.times (Rate.small sz)
      (Rate.plus two one (le_refl (H^12)))) one)
  simp only [indexTape,joinFields,List.length_append]
  exact Rate.plus two (f _ _ dim.count (fun i => (rowTape_length sm i).trans (Rate.times a v)))
    (f _ _ dim.size (fun j => (colTape_spec all r j j).2.trans (Rate.times b v)))

theorem indexTape_fin (G : SignedGraph (Fin n)) (r B : ℕ) (hb : B ≤ n) :
    let xs := List.finRange n
    let rs := rows xs G.pos G.neg B r
    Function.Injective (indexTape rs xs r) ∧
    (indexTape rs xs r (indices rs,keys xs r)).length ≤ (n+524288)^(384*r+1920) := by
  intro xs rs
  have all : ∀ i, i ∈ xs := by simp [xs]
  have len : xs.length = n := List.length_finRange
  have sm : Small n r rs := by
    have h := rows_small all (List.nodup_finRange n) G.pos G.neg B r (hb.trans_eq len.symm)
    rw [len] at h
    exact h
  have dim := dimensions xs G.pos G.neg r B
  rw [len] at dim
  have h : r ≤ (n+524288)^(24*r+120) := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega : 2 ≤ n+524288) r).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have cap := indexTape_bound all len sm dim h (Nat.le_self_pow (by omega) _)
  rw [← pow_mul,show (24*r+120)*16 = 384*r+1920 by ring] at cap
  exact ⟨indexTape_injective sm,cap⟩

#print axioms indexTape_injective
#print axioms indexTape_fin
end CorrelationClustering.Astra.Exec
