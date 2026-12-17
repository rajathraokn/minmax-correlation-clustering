import CorrelationClustering.AstraDeviceIntersect

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

theorem all_run (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (s mask : Tape) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let P := (classScan xs Finset.univ (wireLabel src id) c).1
    ∃ k ≤ n * (60*(n+2)^2+5), Stops batchTable (pending c xs t [] mask)
      (pending c [] t (packedMask P).reverse mask) k := by
  intro xs src t P
  have h := class_run (fun i => List.mem_finRange i) (List.nodup_finRange n)
    get cs j L Finset.univ c s [] mask
  have eq : enumerate xs Finset.univ = xs := by simp [enumerate]
  have code : (fun x => decide (x ∈ P)) = maskBit P := by
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,maskBit_iff]
  dsimp only at h
  rw [runFor_iff,eq,code,List.append_nil,Finset.card_univ,Fintype.card_fin] at h
  exact h

#print axioms all_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

theorem class_restrict (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let hits := fun S => (classScan xs S (wireLabel src id) c).1
    hits Finset.univ ∩ U = hits U := by
  intro xs src hits
  have len : src.rows.length ≤ n :=
    (sourceLabels xs get cs j L).1.property.le.trans (retainSize (List.nodup_finRange n))
  have read (z : Fin n) := wireLabel_spec src id len z
  have eq (S : Finset (Fin n)) := (classScan_spec (fun i => List.mem_finRange i)
    (List.nodup_finRange n) S _ (sourceValue src) _ read c).1
  unfold hits
  rw [eq,eq]
  ext i
  simp [and_comm]

#print axioms class_restrict
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def packedClass := seqTable batchTable intersectTable (fun _ => none)

/-- The query stream depends only on n and the centre. Set membership is
supplied as a reversed mask. The machine returns the ordinary packed key
and the branch bit used by retainEntry. -/
theorem packed_class (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) (s : Tape) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let hits := (classScan xs U (wireLabel src id) c).1
    runFor packedClass (n*(60*(n+2)^2+5)+n+2)
      (liftCfg Sum.inl (pending c xs t [] (packedMask U).reverse)) =
      some (.inr (some (decide hits.Nonempty)),packedMask hits,protect t [],[],[]) := by
  intro xs src t hits
  let P := (classScan xs Finset.univ (wireLabel src id) c).1
  obtain ⟨k,b,h⟩ := all_run get cs j L c s (packedMask U).reverse
  have g := intersect_mask P U (protect t [])
  rw [show P ∩ U = hits from class_restrict get cs j L c U] at g
  rw [runFor_iff]
  refine ⟨k+1+(n+1),by omega,?_⟩
  exact seq_stops (q := intersectTable) (fun _ => none) h g

#print axioms packed_class
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
