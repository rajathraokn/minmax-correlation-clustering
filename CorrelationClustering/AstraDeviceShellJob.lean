import CorrelationClustering.AstraDeviceShellRecord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def shellPayload (k K Z L M : ℕ) (bs : Tape) (xs : List ℚ) :=
  let raw := peripheryTape k K Z L M bs xs
  let ms := cullMasks k K Z L M bs xs
  let us := localRemain k K Z bs xs
  let z := huskLayer k K Z bs xs
  raw ++ (shellTable ms ++ (false :: protect us z))

theorem shell_payload (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let k := (startWord n r).1.1
    let L := (scaleWord k Z).1.2.1
    let raw := shellPayload k K Z L (min B n) (packedMask S) (stretchRows (denseRows read))
    protect raw.reverse (matrixInput read) = (heavyInput read S B r K Z).2.2.2 := by
  intro k L raw
  have eq : (thresholdWord B Z 0).1 = B := by rw [thresholdWord_eq]; simp [threshold,Nat.sqrt_eq']
  let f := fun P => retainExecute (List.nodup_finRange n) B k 0 P L L read
  have h : ∀ P, (f P).1.val.rows = [] := by intro P; rfl
  have e := sprout_bound (packedMask S) k K Z L B (stretchRows (denseRows read))
  rw [show (packedMask S).length = n by simp [packedMask]] at e
  unfold raw
  rw [shellPayload,e,periphery_grid read S k K Z L B,cull_grid read S k K Z L B,
    gate_grid read S k K Z L B,husk_layer read S k K Z L B,heavyInput]
  simp only [eq]
  rw [shell_record _ _ _ f h]

def shellJob (k K Z L M : ℕ) (bs : Tape) (qs : List ℚ) :=
  let t := shellPayload k K Z L M bs (stretchRows qs)
  protect (protect t.reverse (storageMatrix bs.length qs)) []

theorem shell_job (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let k := (startWord n r).1.1
    shellJob k K Z (lightZ k Z) (min B n) (packedMask S) (denseRows read) =
      protect (heavyInput read S B r K Z).2.2.2 [] := by
  intro k
  have e : lightZ k Z = (scaleWord k Z).1.2.1 := by rw [scaleWord_eq]
  rw [shellJob,show (packedMask S).length = n by simp [packedMask],repack_matrix,e,
    shell_payload]

#print axioms shell_payload
#print axioms shell_job
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
