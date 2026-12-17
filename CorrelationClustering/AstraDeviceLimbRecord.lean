import CorrelationClustering.AstraDeviceTrunkPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def limbCount (u : ℕ) (bs : Tape) (qs : List ℚ) :=
  (trunkPack bs.length u (stretchRows qs) (flagPoints bs)).toFinset.card

theorem limb_count (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    limbCount u (packedMask H) (denseRows read) = Q.card := by
  intro vs get Q
  have len : (packedMask H).length = n := by simp [packedMask]
  rw [limbCount,len,flag_points,(trunk_pack read H u).1,Finset.card_image_of_injective _ Fin.val_injective]

theorem limb_size (read : Query (Fin n)) (H : Finset (Fin n)) (B r K Z : ℕ) :
    (UnitBox.wireRow (denseRows read)).length ≤
      (protect (heavyInput read H B r K Z).2.2.2 []).length := by
  apply (trunk_matrix read).trans
  unfold heavyInput
  simp only [protect_length,List.length_nil]
  omega

def limbRecord (k Z B : ℕ) (bs : Tape) (qs ys : List ℚ) :=
  let l := limbCount (128*Z) bs qs
  let scale := heavyZ k Z
  if 1 < l then shellJob k l scale (lightZ k scale) B bs ys else []

theorem limb_record (read : Query (Fin n)) (H : Finset (Fin n)) (B r Z : ℕ) :
    let k := (startWord n r).1.1
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get (scaleWord k Z).1.1 (enumerate vs H)).1.1
    let jobs := jobRecords read Q H B r Z
    ∃ ys : List ℚ, limbRecord k Z (min B n) (packedMask H) (denseRows read) ys = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length ∧
      (1 < Q.card → ∃ src : Query (Fin n), ys = denseRows src) := by
  intro k vs get Q jobs
  let l := (enumerate vs Q).toFinset.card
  let src := (Mix.prepare vs read (fun a b => (get a b).1) (tapeTree vs get Q).1 l).1
  have e : l = Q.card := by rw [show l = (enumerate vs Q).toFinset.card from rfl,
    enum_eq (fun i => List.mem_finRange i)]
  have g : limbCount (128*Z) (packedMask H) (denseRows read) = Q.card := by
    rw [← show (scaleWord k Z).1.1 = 128*Z by rw [scaleWord_eq]]
    exact limb_count read H _
  have s : (scaleWord k Z).1.2.2 = heavyZ k Z := by rw [scaleWord_eq]
  have j : jobs = if 1 < Q.card then protect (heavyInput src H B r l (heavyZ k Z)).2.2.2 [] else [] := by
    unfold jobs jobRecords
    rw [show (scaleWord (startWord n r).1.1 Z).1.2.2 = heavyZ k Z from s]
  by_cases h : 1 < Q.card
  · refine ⟨denseRows src,?_,?_,fun _ => ⟨src,rfl⟩⟩
    · rw [j,if_pos h,limbRecord,g,if_pos h,← e,shell_job]
    · rw [j,if_pos h]
      exact limb_size src H B r l _
  · refine ⟨[],?_,Nat.zero_le _,fun t => (h t).elim⟩
    rw [j,if_neg h,limbRecord,g,if_neg h]

#print axioms limb_count
#print axioms limb_size
#print axioms limb_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
