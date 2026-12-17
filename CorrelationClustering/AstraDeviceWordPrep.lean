import CorrelationClustering.AstraDeviceSetWidth
import CorrelationClustering.AstraDeviceOptionPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def wordStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (z : Tape) : Four Tape :=
  (opackMarked (optionWords p (List.finRange n)) (protect z.reverse
    (protect (packedMask S) (protect (passRaw ps).reverse []))),
    protect (packedMask U) (scaleTape Z),[],matrixInput read)

def wordSplit := seqTable optPack splitMasks (fun _ => .inl .start)

theorem word_split (hn : 0 < n) (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :
    Stops wordSplit (.inl .s0,wordStart read Z ps S U p z)
      (.inr (.inr (.inr .halt)),sharedMaskStart read Z ps U (layerSuffix S U p z))
      (packTime n z+1+splitTime n (optionFeed p z)) := by
  exact seq_stops (q := splitMasks) (fun _ => .inl .start)
    (option_pack hn p z (protect (packedMask S) (protect (passRaw ps).reverse []))
      (protect (packedMask U) (scaleTape Z)) (matrixInput read))
    (split_mask_start read Z ps S U p z)

def wordPrep := seqTable wordSplit setWidth (fun _ => .inl .start)

theorem word_prep (hn : 0 < n) (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (prev : RetainTable n)
    (z : Tape) (len : prev.length ≤ n) :
    let tail := childTail S prev z
    ∃ i, i+1 ≤ 10*passBudget n + 6*z.length ∧
      Stops wordPrep (.inl (.inl .s0),wordStart read Z ps S U p tail)
        (.inr (.inr .done),sizedMaskStart read Z ps U (layerSuffix S U p tail)) i := by
  intro tail
  obtain ⟨i,hi,h⟩ := set_width read Z ps U (layerSuffix S U p tail)
  have a := option_charge hn S prev z len
  have b := split_mask_charge hn S p prev z len
  have c := mask_twin_charge hn
  exact ⟨packTime n tail+1+splitTime n (optionFeed p tail)+1+i,by unfold tail; omega,
    seq_stops (q := setWidth) (fun _ => .inl .start) (word_split hn read Z ps S U p tail) h⟩

#print axioms word_split
#print axioms word_prep
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
