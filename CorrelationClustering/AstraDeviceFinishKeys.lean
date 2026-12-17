import CorrelationClustering.AstraDeviceSetupRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def keepKeys := seqTable indexKeys saveCaller (fun _ => false)
def finishKeys := seqTable keepKeys seekKeys (fun _ => SeekKeyPC.next)

theorem finish_keys (rows : BitRows n) (order : rows.map Prod.fst = List.finRange n) (z : Tape) :
    ∃ k ≤ findTime rows+z.length+2,
      Stops finishKeys (.inl (.inl (.inl .start)),unary n,keyQueries rows [],wordBits (n := n) none,z)
        (.inr .done,[],keyIndex rows [],writtenIds ((bitAnswers rows).map Prod.fst) z.reverse,[]) k := by
  have g := zip_run rows order [] z
  have a := seek_save (keyQueries rows []) (keyIndex rows []) [] z
  rw [List.append_nil] at a
  have s := seq_stops (q := saveCaller) (fun _ => false) g a
  obtain ⟨i,hi,h⟩ := seek_batch rows [] [] z.reverse
  have r := seq_stops (p := keepKeys) (q := seekKeys) (fun _ => SeekKeyPC.next) s h
  exact ⟨_,by unfold findTime; omega,r⟩

#print axioms finish_keys
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def selectGrid (r : Bool) := seqTable takeGrid (chooseKeys r) (fun _ => ChoosePC.next)
def prepareKeys (r : Bool) := seqTable (selectGrid r) keySetup (fun _ => KeySetup.count)
def keyTime (r : Bool) (f : Fin n → List (Mark (Fin n))) (z : Tape) :=
  let xs := List.finRange n
  6*n+3+1+(intakeCost f xs+1)+1+(choices r f xs+1)+1+setupTime n z

theorem prepare_keys (r : Bool) (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (g : Fin n → Fin n) (ps : List (Pass (Fin n))) (len : ∀ i, (f i).length = (blank ps).length)
    (z : Tape) :
    Stops (prepareKeys r)
      (.inl (.inl (.inl .start)),decisionOut Q H U f (blank ps) z (returned r g (List.finRange n) []))
      (.inr .done,unary n,keyQueries (splitRows r f (blank ps) g) [],wordBits (n := n) none,z)
      (keyTime r f z) := by
  have a := resume_run Q H U f (blank ps) z (returned r g (List.finRange n) [])
  have b := choose_run r f Q g ps len z
  have c := seq_stops (q := chooseKeys r) (fun _ => ChoosePC.next) a b
  exact seq_stops (q := keySetup) (fun _ => KeySetup.count) c
    (setup_run n (keyQueries (splitRows r f (blank ps) g) []) z)

#print axioms prepare_keys
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
