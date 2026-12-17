import CorrelationClustering.AstraDeviceSiblingSplit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def attachParent := seqTable savedHits returnTouch
  (fun _ => .inl (.inl (.inl (.inl (.inl .start)))))

theorem attach_parent (hn : 0 < n) (read : Query (Fin n)) (Z k K : ℕ)
    (S U : Finset (Fin n)) (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n))
    (z : Tape) (cap : passBudget n ≤ K) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let w := layerSuffix S U (sourceValue p.val) z
    let ids := xs.map (sourceValue f.val)
    let lab := (retainFinal (List.nodup_finRange n) get S U u p f).1
    ∃ i, 1+i ≤ 235*nodeCost read Z u K w ∧
      Stops attachParent (.inl (.inl (.inl (.inl (.inl .labels)))),[],
        savedTapes read Z w,[],writtenIds ids [])
        (.inr (.inr .done),[],z,[],writtenIds (xs.map (sourceValue lab.val)) []) i := by
  intro xs get u w ids lab
  obtain ⟨i,hi,h⟩ := hit_saved read S U Z k (optionFeed (sourceValue p.val) z) (writtenIds ids [])
  obtain ⟨j,hj,t⟩ := touch_final get S U u p f z hn
  have a : 1+i ≤ 4*nodeCost read Z u K w := (Nat.add_le_add_left hi 1).trans
    (hit_cost read Z u K w ids hn (by simp [ids,xs]) cap)
  have b : 1+j ≤ 231*nodeCost read Z u K w := (Nat.add_le_add_left hj 1).trans
    (layer_touch_cost read S U (sourceValue p.val) Z u K cap z)
  exact ⟨i+1+j,by omega,seq_stops (q := returnTouch)
    (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) h t⟩

def parentLimit (read : Query (Fin n)) (r Z R : ℕ) (w : Tape) :=
  let k := (startWord n r).1.1
  let p := (scaleWord k Z).1
  siblingLimit read r p.2.1 w + R + 260*nodeCost read Z p.1 (passBudget n*k) w

theorem parent_limit (read : Query (Fin n)) (r Z R : ℕ) (w : Tape) :
    let k := (startWord n r).1.1
    let p := (scaleWord k Z).1
    let get := (meterMatrix (List.finRange n) read).1
    let D := passBudget n*k
    let T := siblingLimit read r p.2.1 w+1+(stageTime read Z+1+(matrixTime get p.1+1)+
      6177617*((5*n+16)*D))
    T+1+(R+2+returnCost (4*D+6*(savedTapes read Z w).length))+
      235*nodeCost read Z p.1 D w ≤ parentLimit read r Z R w := by
  intro k p get D T
  have h := node_cost read Z p.1 D w
  change _ ≤ siblingLimit read r p.2.1 w + R + 260*nodeCost read Z p.1 D w
  unfold T returnCost get
  omega

theorem parent_space (s a : ℕ) : s+17*a+4*a ≤ s+21*a := by
  omega

#print axioms attach_parent
#print axioms parent_limit
#print axioms parent_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
