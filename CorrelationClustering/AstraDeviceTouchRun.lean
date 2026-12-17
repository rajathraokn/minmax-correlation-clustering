import CorrelationClustering.AstraDeviceTouchBudget

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def makeTouch := seqTable buildTouch touchDriver (fun _ => .inr .next)

theorem touch_run (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (z : Tape) (hn : 0 < n) :
    let xs := List.finRange n
    let a := bitPairs (maskBit U) (maskBit hit) xs
    let w := touchBuffer f p z
    let t := protect (touchTable hit f) []
    let y := keyQueries (touchKeys U hit f p xs) []
    let v := touchHeader n z
    ∃ i ≤ 3*touchBudget n z,
      Stops makeTouch (.inl .start,[],a,w,[])
        (.inr (.inr .done),[],t,y.reverse,v.reverse) i := by
  intro xs a w t y v
  have b := touch_budget U hit f p z hn
  have start := touch_build U hit f (optionStream p xs v.reverse)
  obtain ⟨i,hi,h⟩ := touch_batch U hit f p xs [] v.reverse
  rw [List.append_nil] at h
  have bound : i ≤ touchBudget n z := by
    rw [show xs.length = n from List.length_finRange] at hi
    exact (hi.trans (touch_cost hn)).trans (Nat.le_add_right _ _)
  have run := seq_stops (q := touchDriver) (fun _ => .inr .next) start h
  refine ⟨touchBuildTime n w+1+i,?_,run⟩
  have lim : touchBuildTime n w ≤ touchBudget n z := b.2.2.1
  have pos : 4 ≤ touchBudget n z := b.1
  omega

#print axioms touch_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def preparedTouch := seqTable makeTouch touchReady (fun _ => .clear)

theorem touch_prepared (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (z : Tape) (hn : 0 < n) :
    let xs := List.finRange n
    let a := bitPairs (maskBit U) (maskBit hit) xs
    let w := touchBuffer f p z
    let y := keyQueries (touchKeys U hit f p xs) []
    ∃ i ≤ 18*touchBudget n z,
      Stops preparedTouch (.inl (.inl .start),[],a,w,[])
        (.inr .done,[],y,touchHeader n z,[]) i := by
  intro xs a w y
  let t := protect (touchTable hit f) []
  let v := touchHeader n z
  obtain ⟨i,hi,h⟩ := touch_run U hit f p z hn
  have b := touch_budget U hit f p z hn
  have init : a.length+w.length ≤ touchBudget n z := b.2.1
  have pos : 4 ≤ touchBudget n z := b.1
  have size := (stops_space h h.1).2
  change tapeSize ((),[],t,y.reverse,v.reverse) ≤ tapeSize ((),[],a,w,[])+4*i at size
  simp only [tapeSize,List.length_nil,List.length_reverse] at size
  refine ⟨i+1+readyCost t y v,?_,seq_stops (q := touchReady) (fun _ => .clear) h
    (touch_ready t y v)⟩
  unfold readyCost
  omega

#print axioms touch_prepared
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
