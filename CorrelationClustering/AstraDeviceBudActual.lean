import CorrelationClustering.AstraDeviceBudScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem bud_zip (rows : TwigData) :
    (rows.map Prod.fst).zip (rows.map Prod.snd) = rows := by
  induction rows with
  | nil => rfl
  | cons p rows ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]

def budRows (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :=
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
  twigRows ds (fun P => (Mix.execute vs B k 1 P L L read).1)

theorem bud_rows (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    let rows := budRows read S B r K Z
    let ms := cullMasks a.k K Z L M a.bs (stretchRows a.qs)
    ms.zip (rows.map Prod.snd) = rows := by
  intro a L M rows ms
  have e : rows.map Prod.fst = ms :=
    (twig_children read S B a.k K Z L (thresholdWord B Z 1).1).1
  rw [← e,bud_zip]

theorem bud_actual (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
  let a := nodeTask w S B r K Z
  let L := (scaleWord a.k Z).1.2.1
  let M := min (thresholdWord B Z 1).1 n
  let jobs := (UnitBox.wireSplit a.v).2
  let i := cullData a L (min B n) M jobs
  sproutValid a i ∧ ∃ ds : List (Finset (Fin n)), i.masks = ds.map packedMask := by
  intro node l m js data
  obtain ⟨jobs,ev⟩ := sprout_parent w S B r K Z
  let a := nodeTask w S B r K Z
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs w).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
  let i := cullData a L (min B n) (min M n) jobs
  have em : i.masks = ds.map packedMask := cull_grid w S k K Z L M
  have e : js = jobs := by
    change (UnitBox.wireSplit (nodeTask w S B r K Z).v).2 = jobs
    rw [ev,← reply_pair,UnitBox.wire_split]
  unfold data
  rw [e]
  refine ⟨?_,ds,em⟩
  have len : a.bs.length = n := by
    change (packedMask S).length = n
    simp [packedMask]
  change sproutValid a i
  refine ⟨?_,?_,?_,ev,?_⟩
  · rw [len]
    exact congrArg Prod.fst (startWord_spec n r).1
  · rw [len]
    exact min_le_right _ _
  · rw [len]
    exact min_le_right _ _
  · have eq : sproutList a i = siblingWords w B r L ds := by
      rw [sproutList,em]
      exact sprout_words w ds B r L
    rw [eq]
    exact weave_suffix w S B r Z L ds a rfl rfl rfl rfl rfl rfl

#print axioms bud_zip
#print axioms bud_rows
#print axioms bud_actual
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
