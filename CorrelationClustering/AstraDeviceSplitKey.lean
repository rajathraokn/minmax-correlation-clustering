import CorrelationClustering.AstraDeviceStagedRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem codeTape_eq (x y : List (Mark (Fin n))) : codeTape x = codeTape y ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  exact (code_prefix x y trivial trivial [] [] (by rw [h])).1

#print axioms codeTape_eq
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Keep the existing code for ordinary rows. On the recursive branch
only the rows marked by the unfiltered flag need the returned label. -/
def splitBits (recurs flag : Bool) (code : Tape) (g : Fin n → Fin n) (v : Fin n) :=
  if recurs && flag then true::wordBits (some (g v)) else false::code

def branchBits (recurs : Bool) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) (v : Fin n) :=
  splitBits recurs (decide (f v = b)) (codeTape (f v)) g v

theorem split_bits (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) (recurs : Bool) (flat : recurs = false → ∀ i j, g i = g j)
    (x y : Fin n) :
    branchBits recurs f b g x = branchBits recurs f b g y ↔ splitKey f b g x = splitKey f b g y := by
  cases recurs with
  | false =>
    simp only [branchBits,splitBits,Bool.false_and,Bool.false_eq_true,if_false,List.cons.injEq,
      true_and,codeTape_eq]
    constructor
    · intro h
      simp only [splitKey,h,flat rfl x y]
    · exact fun h => congrArg Prod.fst h
  | true =>
    by_cases hx : f x = b <;> by_cases hy : f y = b
    · simp [branchBits,splitBits,splitKey,hx,hy,wordBits_eq]
    · simp [branchBits,splitBits,splitKey,hx,hy]
    · simp [branchBits,splitBits,splitKey,hx,hy]
    · simp [branchBits,splitBits,splitKey,hx,hy,codeTape_eq]

#print axioms split_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_rep {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (H Q : Finset (Fin n)) (next : RetainResume n)
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (len : ∀ v, (f v).length = b.length) :
    let branch := retainBranch xs get H Q next
    let lab := (retainSplit nd f b branch.1).1
    sourceValue lab.val =
      rep xs (branchBits (decide (1 < Q.card)) f b (sourceValue branch.1.val)) := by
  intro branch lab
  have flat (h : decide (1 < Q.card) = false) (i j : Fin n) :
      sourceValue branch.1.val i = sourceValue branch.1.val j := by
    have e : ¬ 1 < Q.card := of_decide_eq_false h
    simp only [branch,retainBranch,if_neg e,(sourceHead_spec xs).1]
    exact (rep_eq all (fun _ => ()) i j).mpr rfl
  have g := (retainSplit_spec all nd f b branch.1 len).1
  rw [(labelTable_spec all _).1] at g
  apply g.trans
  funext v
  simp only [rep,split_bits f b (sourceValue branch.1.val) _ flat]

#print axioms split_rep
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
