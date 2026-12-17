import CorrelationClustering.AstraDeviceSplitScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def splitWidth (n k : ℕ) := k*(2+2*(n+1))+labelWidth n+2

theorem split_width (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (r : Bool) (v : Fin n) :
    let f := (retainCodes (List.nodup_finRange n) U ps tab).1
    (branchBits r f b g v).length ≤ splitWidth n ps.length := by
  intro f
  have w : (codeTape (f v)).length ≤ ps.length*(2+2*(n+1))+1 := code_width ps U tab v
  unfold branchBits splitBits splitWidth
  split <;> simp only [List.length_cons,wordBits,field_length] <;> omega

#print axioms split_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_bill (k : ℕ) (pos : 0 < k) :
    n * (n * (2*splitWidth n k+labelWidth n+2)+1) ≤ passBudget n * k := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold splitWidth passBudget
  rw [Nat.mul_assoc n (2 * _)]
  apply Nat.mul_le_mul_left
  apply le_trans (b := n * (2*(k*(2+2*(n+1))+(n+1)+2)+(n+1)+2)+1)
  · gcongr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_eq_add_one]
  ring_nf
  omega

#print axioms split_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def splitRows (recurs : Bool) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) : BitRows n :=
  (List.finRange n).map fun x => (x,branchBits recurs f b g x)

/-- Compare the returned codes or the flagged labels at most once per
ordered pair. The charge covers the key scans, excluding key construction. -/
theorem split_result (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (next : RetainResume n) (pos : 0 < ps.length) :
    let xs := List.finRange n
    let nd := List.nodup_finRange n
    let f := (retainCodes nd U ps tab).1
    let b := blank (ps.map viewPass)
    let H := (heavyScan xs U f b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let g := (retainBranch xs get H Q next).1
    let rows := splitRows (decide (1 < Q.card)) f b (sourceValue g.val)
    (bitAnswers rows).map Prod.fst = xs.map (sourceValue (retainSplit nd f b g).1.val) ∧
      ((bitAnswers rows).map Prod.snd).sum ≤ passBudget n * ps.length := by
  intro xs nd f b H Q g rows
  have len (v) : (f v).length = b.length := by
    simp only [f,b,retainCodes,retainRow,blank,List.length_map]
  have e : sourceValue (retainSplit nd f b g).1.val =
      rep xs (branchBits (decide (1 < Q.card)) f b (sourceValue g.val)) :=
    split_rep List.mem_finRange nd get H Q next f b len
  obtain ⟨h,c⟩ := split_batch _ xs _ (split_width ps U tab b (sourceValue g.val) (decide (1 < Q.card)))
  rw [e]
  refine ⟨h,c.trans ?_⟩
  rw [show xs.length = n from List.length_finRange]
  exact split_bill ps.length pos

#print axioms split_result
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
