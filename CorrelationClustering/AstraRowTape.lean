import CorrelationClustering.AstraColumnTape

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {n r : ℕ} {rs : List (Row (Fin n))}

def signedTape (w : ℕ) (x : ℤ) := polarity x :: field w x.natAbs

theorem signed_prefix (w : ℕ) : Prefix (signedTape w) (fun x => x.natAbs ≤ w) := by
  intro x y hx hy u v h
  simp only [signedTape,List.cons_append,List.cons.injEq] at h
  obtain ⟨eq,t⟩ := field_prefix w _ _ (hx.trans_lt Nat.lt_two_pow_self)
    (hy.trans_lt Nat.lt_two_pow_self) u v h.2
  exact ⟨by rw [← signed_abs x,← signed_abs y,h.1,eq],t⟩

def rowTape (x : Row (Fin n)) :=
  framed (joinFields (signedTape (n+1)) colTape) x.terms ++ signedTape (n+1) x.bound

theorem row_prefix : Prefix (rowTape (n := n))
    (fun x => x.bound.natAbs ≤ n+1 ∧ ∀ t ∈ x.terms, t.1.natAbs ≤ n+1) := by
  intro x y hx hy u v h
  simp only [rowTape,List.append_assoc] at h
  have ok := framed_prefix (join_prefix (signed_prefix (n+1)) (col_prefix (n := n)))
  obtain ⟨terms,e⟩ := ok x.terms y.terms (fun t l => ⟨hx.2 t l,trivial⟩)
    (fun t l => ⟨hy.2 t l,trivial⟩) _ _ h
  obtain ⟨b,t⟩ := signed_prefix (n+1) _ _ hx.1 hy.1 u v e
  exact ⟨by cases x; cases y; dsimp only at terms b; rw [terms,b],t⟩

theorem rowTape_length (sm : Small n r rs) (x : Ids rs) :
    (rowTape x.val).length ≤ rowFeeKey n r * vertexFee n := by
  obtain ⟨len,_,ts⟩ := sm x.val (List.mem_toFinset.mp x.property)
  have one : 1 ≤ vertexFee n := by unfold vertexFee; omega
  have sign : n+1+1 ≤ intFee (n+1) * vertexFee n :=
    (show n+1+1 ≤ intFee (n+1) by unfold intFee; omega).trans (Nat.le_mul_of_pos_right _ one)
  let k := (intFee (n+1)+(5*r+6))*vertexFee n
  have aux (t : ℤ × Col (Fin n)) (ht : t ∈ x.val.terms) :
      (joinFields (signedTape (n+1)) colTape t).length ≤ k := by
    have d := (colTape_length t.2).trans (colWidth_le _ _)
    have cap : 5*t.2.1.length+6 ≤ 5*r+6 := by have := (ts t ht).2; omega
    simp only [joinFields,List.length_append,signedTape,List.length_cons,field_length]
    unfold k
    rw [add_mul]
    exact Nat.add_le_add sign (d.trans (Nat.mul_le_mul_right _ cap))
  have b := framed_length _ _ k aux
  have step : 1+k ≤ pairFee r (n+1)*vertexFee n := by
    unfold pairFee
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left one _
  simp only [rowTape,List.length_append,signedTape,List.length_cons,field_length]
  unfold rowFeeKey
  rw [add_mul,add_mul,mul_assoc,one_mul]
  exact Nat.add_le_add (b.trans (Nat.add_le_add (Nat.mul_le_mul len step) one)) sign

theorem rowTape_spec (sm : Small n r rs) (x y : Ids rs) :
    (rowTape x.val = rowTape y.val ↔ x = y) ∧
    (rowTape x.val).length ≤ rowFeeKey n r * vertexFee n := by
  have fit (z : Ids rs) := sm z.val (List.mem_toFinset.mp z.property)
  refine ⟨⟨fun h => ?_,by rintro rfl; rfl⟩,rowTape_length sm x⟩
  exact Subtype.ext (row_prefix x.val y.val
    ⟨(fit x).2.1,fun t l => ((fit x).2.2 t l).1⟩
    ⟨(fit y).2.1,fun t l => ((fit y).2.2 t l).1⟩ [] [] (by rw [h])).1

#print axioms row_prefix
#print axioms rowTape_spec
end CorrelationClustering.Astra.Exec.Bits
