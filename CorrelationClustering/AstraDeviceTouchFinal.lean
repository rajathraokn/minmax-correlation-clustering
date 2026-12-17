import CorrelationClustering.AstraDeviceTouchFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_final (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) (z : Tape) (hn : 0 < n) :
    let xs := List.finRange n
    let ids := xs.map (sourceValue f.val)
    let lab := (retainFinal (List.nodup_finRange n) get S U u p f).1
    let w := optionFeed (sourceValue p.val) z
    ∃ i ≤ 230*touchBudget n z,
      Stops returnTouch (.inl (.inl (.inl (.inl (.inl .start)))),[],
        hitMask U (hitSet get S U u),w ++ (writtenIds ids []).reverse,[])
        (.inr .done,[],z,[],writtenIds (xs.map (sourceValue lab.val)) []) i := by
  intro xs ids lab w
  exact touch_return U (hitSet get S U u) (sourceValue f.val) (sourceValue p.val) z hn
    (xs.map (sourceValue lab.val)) (by simp [xs]) (touch_labels U (hitSet get S U u) f p)

#print axioms touch_final
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def layerSuffix (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :=
  hitSuffix S U (optionFeed p z)

theorem layer_suffix (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :
    (layerSuffix S U p z).length = 3*n+1+
      (n*(2*labelWidth n+1)+(n+(2*labelWidth n+z.length+1+1))) := by
  simp only [layerSuffix,hit_suffix_length,optionFeed,List.length_reverse,option_stream_length,
    touchHeader,unary,List.length_append,List.length_replicate,heavyWidth,List.length_cons,
    List.length_finRange,Nat.add_assoc]

#print axioms layer_suffix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem layer_touch_cost (read : Query (Fin n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (Z u K : ℕ) (cap : passBudget n ≤ K) (z : Tape) :
    1+230*touchBudget n z ≤ 231*nodeCost read Z u K (layerSuffix S U p z) := by
  have m : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [touchBudget,nodeCost]
  rw [layer_suffix]
  omega

#print axioms layer_touch_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
