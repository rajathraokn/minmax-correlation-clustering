import CorrelationClustering.AstraDeviceSproutWords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

structure SproutInput where
  L : ℕ
  B : ℕ
  M : ℕ
  masks : List Tape
  jobs : Tape

def sproutPass (a : NodeTask) (i : SproutInput) :=
  peripheryTape a.k a.K a.Z i.L i.M a.bs (stretchRows a.qs)

def sproutList (a : NodeTask) (i : SproutInput) :=
  peripheryWords a.k i.L i.B (stretchRows a.qs) i.masks

def sproutValid (a : NodeTask) (i : SproutInput) :=
  a.k = rounds a.bs.length ∧ i.B ≤ a.bs.length ∧ i.M ≤ a.bs.length ∧
  a.v = protect (sproutPass a i).reverse i.jobs ∧
  sheetValid a (weaveFull a i.L (sproutList a i))

theorem sprout_valid (a : NodeTask) (i : SproutInput) (h : sproutValid a i) :
    a.k ≤ nodeCap a ∧ i.B ≤ nodeCap a ∧ i.M ≤ nodeCap a ∧ i.jobs.length ≤ a.v.length := by
  obtain ⟨eq,hb,hm,ev,_⟩ := h
  have lg := Nat.log_le_self 2 a.bs.length
  rw [rounds,Nat.log2_eq_log_two] at eq
  have len := congrArg List.length ev
  rw [protect_length] at len
  unfold nodeCap bundleCap denseCap flagCap
  omega

theorem sprout_parent (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let L := (scaleWord a.k a.Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    ∃ jobs, a.v = protect (peripheryTape a.k K Z L M a.bs (stretchRows a.qs)).reverse jobs := by
  intro a L M
  have e := sprout_bound (packedMask S) (startWord n r).1.1 K Z L (thresholdWord B Z 1).1
    (stretchRows (denseRows read))
  rw [show (packedMask S).length = n by simp [packedMask]] at e
  change ∃ jobs, a.v = protect
    (peripheryTape (startWord n r).1.1 K Z L M (packedMask S) (stretchRows (denseRows read))).reverse jobs
  unfold M
  rw [e,periphery_grid]
  exact ⟨_,rfl⟩

theorem sprout_actual (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ i, sproutValid a i ∧ ∃ (w : Query (Fin n)) (S : Finset (Fin n))
      (ds : List (Finset (Fin n))), a.qs = denseRows w ∧ a.bs = packedMask S ∧
      i.masks = ds.map packedMask := by
  intro a ha
  obtain ⟨w,S,B,K,Z,rfl⟩ := weave_run G r a ha
  obtain ⟨ds,h⟩ := weave_node w S B r K Z
  obtain ⟨jobs,ev⟩ := sprout_parent w S B r K Z
  let L := (scaleWord (startWord n r).1.1 Z).1.2.1
  let i : SproutInput := ⟨L,min B n,min (thresholdWord B Z 1).1 n,ds.map packedMask,jobs⟩
  have len : (nodeTask w S B r K Z).bs.length = n := by
    change (packedMask S).length = n
    simp [packedMask]
  refine ⟨i,⟨?_,?_,?_,ev,?_⟩,w,S,ds,rfl,rfl,rfl⟩
  · rw [len]
    exact congrArg Prod.fst (startWord_spec n r).1
  · rw [len]
    exact min_le_right _ _
  · rw [len]
    exact min_le_right _ _
  · have eq : sproutList (nodeTask w S B r K Z) i = siblingWords w B r L ds :=
      sprout_words w ds B r L
    rw [eq]
    exact h

#print axioms sprout_valid
#print axioms sprout_parent
#print axioms sprout_actual
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
