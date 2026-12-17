import CorrelationClustering.AstraDeviceTrialRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridTrials (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  trialBits (indexedScore xs get T T u k m) (ticks m)

theorem trial_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (gridTrials get S m u k).length = m ∧
    trialValue true 0 (gridTrials get S m u k) = chosenTick get S m u k := by
  constructor
  · simp [gridTrials,trialBits,ticks]
  · unfold gridTrials chosenTick
    dsimp only
    exact trial_ticks ..

def trialBatch := seqTable tallyBatch trialTable (fun _ => .start)
def trialWork (n c : ℕ) (bs : Tape) := tallyWork n c+1+(trialTime c true 0 bs+1)

theorem trial_batch (n c : ℕ) (bs a t z v : Tape) :
    Stops trialBatch (.inl (.inl (.inl (.inl .first))),a,tallyHeader n c t,z,protect bs v)
      (.inr .done,emitWord c (trialValue true 0 bs) a,t,stampCount n c z,v)
      (trialWork n c bs) := by
  have g := tally_batch n c a t z (protect bs v)
  have h := trial_run c bs a t (unary n ++ false::spreadCount n c z) v
  exact seq_stops (q := trialTable) (fun _ => .start) g h

def trialInput (cs : List (Fin n)) (row : List ℚ) (bs : Tape) (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false],tallyHeader n cs.length (UnitBox.wireRow row ++ false::u),
    false::false::false::z,protect bs (false::v))

theorem trial_input (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k Z : ℕ) (row : List ℚ) (t z v : Tape) :
    let cs := gridCenters get S m u k
    let bs := gridTrials get S m u k
    Stops trialBatch (.inl (.inl (.inl (.inl .first))),trialInput cs row bs Z t z v)
      (.inr .done,emitInput cs row (chosenTick get S m u k) Z t z v)
      (trialWork n S.card bs) := by
  intro cs bs
  have e : cs.length = S.card := (grid_centers get S m u k).1
  have r : trialValue true 0 bs = chosenTick get S m u k := (trial_grid get S m u k).2
  rw [← r,← e]
  unfold trialInput emitInput
  dsimp only
  exact trial_batch n cs.length bs _ _ _ _

theorem trial_charge (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (m u k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    trialWork n S.card (gridTrials get S m u k)+1 ≤ passBudget n+radixSize read m k Z ^ 6 := by
  intro get
  have t := tally_cap hn S
  have g := trial_cap read S.card m k Z _ (trial_grid get S m u k).1
  unfold trialWork
  omega

#print axioms trial_grid
#print axioms trial_batch
#print axioms trial_input
#print axioms trial_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
