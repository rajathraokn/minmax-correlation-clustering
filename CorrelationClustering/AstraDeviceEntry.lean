import CorrelationClustering.AstraDeviceBranch
import CorrelationClustering.AstraRetainKeys
import CorrelationClustering.AstraDeviceSpace

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def entryStart (c : Fin n) (t : Tape) (P U : Finset (Fin n)) : Config BranchPC :=
  liftCfg Sum.inl (boxed (rawStart c t U).2 (liftCfg Sum.inl (rawStart c t P)))

def childFromRun (tab : RetainTable n) (c : Fin n) (out : Config BranchPC) :=
  match out.1 with
  | .inr (some _) => (packedProbe c out.2.1 n (packedTable tab)).1
  | _ => c

/-- The scan controller supplies the actual branch and child key for
retainEntry. The final packed probe and separate label lookup are external. -/
theorem entry_runs (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (P U : Finset (Fin n)) (c : Fin n) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1
    let t := rowInput id none src.val.rows []
    ∃ k ≤ 400*(n+2)^3, ∃ d, Stops branchClass (entryStart c t P U) d k ∧
      ∀ tab : RetainTable n, ((wireLabel src.val id c).1,childFromRun tab c d) =
        (retainEntry xs U (src,P) tab c).1 := by
  intro xs src t
  let look := wireLabel src.val id
  let active := (classScan xs P look c).1
  let hits := (classScan xs U look c).1
  let s := (rawStart c t U).2
  obtain ⟨k,b,h⟩ := (runFor_iff _ _ _ _).mp (raw_class get cs j L c P)
  change Stops rawClass _ (rawExit (decide active.Nonempty),packedMask active,protect t [],[],[]) k at h
  by_cases ok : active.Nonempty
  · rw [decide_eq_true ok] at h
    obtain ⟨l,e,g⟩ := (runFor_iff _ _ _ _).mp (raw_class get cs j L c U)
    have run := take_call h s g
    refine ⟨_,?_,_,run,?_⟩
    · have len : src.val.rows.length = n := src.property.trans List.length_finRange
      simp only [protect_length,t,rowInput,List.length_append,wire_length,len,wireSize,
        List.length_nil,Nat.add_zero,wordBits,field_length,packedMask,List.length_map,List.length_finRange]
      apply le_trans _ (branch_cap n (labelWidth n) (Nat.size_le.mpr Nat.lt_two_pow_self))
      gcongr
    · intro tab
      change (_, (packedProbe c (packedMask hits) n (packedTable tab)).1) = _
      simp only [retainEntry,show (classScan xs P (wireLabel src.val id) c).1.Nonempty from ok,
        if_true]
      rfl
  · rw [decide_eq_false ok] at h
    refine ⟨_,?_,_,skip_call h s,?_⟩
    · have pos : 1 ≤ (n+2)^3 := Nat.one_le_pow _ _ (by omega)
      omega
    · intro tab
      change (_,c) = _
      simp only [retainEntry,show ¬(classScan xs P (wireLabel src.val id) c).1.Nonempty from ok,
        if_false]

#print axioms entry_runs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
