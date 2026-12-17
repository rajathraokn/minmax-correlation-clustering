import CorrelationClustering.AstraDeviceStateRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox
variable {n : ℕ}

def clockStages (r : ℕ) := 4445*r+22238
def clockBase (n : ℕ) := List.replicate n true
def clockCount (n i : ℕ) := 4*(n+524288)^i

def clockInput (G : SignedGraph (Fin n)) (r : ℕ) :=
  UnitBox.wirePair (clockBase n) (stateTape r (barkInitial G r))

def clockStage (G : SignedGraph (Fin n)) (r i : ℕ) :=
  UnitBox.wirePair (clockBase n) (UnitBox.wirePair (stateTicks (clockCount n i))
    (UnitBox.wirePair [] (stateTape r (barkInitial G r))))

theorem clock_match (G : SignedGraph (Fin n)) (r : ℕ) :
    clockStage G r (clockStages r) = UnitBox.wirePair (clockBase n) (stateClock G r) := by
  rfl

theorem clock_grow (n i : ℕ) : clockCount n (i+1) = (n+524288)*clockCount n i := by
  rw [clockCount,clockCount,pow_succ]
  ring

theorem clock_length (G : SignedGraph (Fin n)) (r i : ℕ) :
    (clockStage G r i).length = (clockInput G r).length + 4*clockCount n i + 2 := by
  rw [clockStage,clockInput,state_pair,state_pair,state_pair,state_pair,state_ticks,List.length_nil]
  omega

def clockCap (n r : ℕ) := 678*((n+524288)^clockStages r)^14

theorem clock_cap (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    (clockInput G r).length ≤ clockCap n r ∧
    ∀ i ≤ clockStages r, (clockStage G r i).length ≤ clockCap n r := by
  have a : n ≤ ((n+524288)^clockStages r)^14 := by
    apply le_trans (Nat.le_add_right n 524288)
    rw [← pow_mul]
    exact Nat.le_self_pow (by unfold clockStages; omega) _
  have final : (clockStage G r (clockStages r)).length ≤ clockCap n r := by
    have e := (state_clock G r hn).2
    rw [clock_match,state_pair,clockBase,List.length_replicate,clockCap]
    unfold clockStages at *
    omega
  rw [clock_length] at final
  refine ⟨by omega,?_⟩
  intro i hi
  have h : clockCount n i ≤ clockCount n (clockStages r) :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hi)
  rw [clock_length]
  omega

theorem clock_power (T : Polynomial ℕ) (n : ℕ) (ε : ℝ)
    (he : 0 < ε) (hn : 2 ≤ n) :
    let r := ⌈4/ε⌉₊
    T.eval (clockCap n r) ≤ T.eval 678 * n^(800360*⌈1/ε⌉₊*(14*T.natDegree)) := by
  intro r
  have cap : clockCap n r ≤ 678*(((n+524288)^clockStages r)^7)^2 := by
    rw [clockCap,← pow_mul ((n+524288)^clockStages r) 7 2,show 7*2 = 14 from rfl]
  have pos : 0 < ((n+524288)^clockStages r)^7 := by positivity
  have b := pricing_scale T cap pos
  rw [← pow_mul,← Nat.mul_assoc] at b
  apply b.trans
  rw [pow_mul n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (remove_offset hn ε he 4445 22238) _)

def clockCost (T : Polynomial ℕ) (n r : ℕ) := (clockStages r + 2) * T.eval (clockCap n r)

theorem clock_rate (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → clockCost T n r ≤
      ((clockStages r+2)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree))) := by
  intro δ r a
  obtain ⟨len,eq,approx,_⟩ := state_rate T G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  rw [clockCost,Nat.mul_assoc (clockStages r+2)]
  exact Nat.mul_le_mul_left _ (clock_power T n δ (lt_min he (by norm_num)) hn)

#print axioms clock_match
#print axioms clock_grow
#print axioms clock_length
#print axioms clock_cap
#print axioms clock_power
#print axioms clock_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
