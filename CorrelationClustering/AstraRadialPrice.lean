import CorrelationClustering.AstraRadialPower
import CorrelationClustering.AstraRadialSetup

namespace CorrelationClustering.Astra.Exec
open LP Bits.Radial
variable {V : Type*} [DecidableEq V] {xs : List V}

def radialPrice (xs : List V) (B : ℕ) : Price V := fun s S D Z w reads =>
  let n := xs.length
  let m := ⌊D / (32 * (1 / (128 * (Z : ℚ))))⌋₊
  let H := room xs (distance w) m (rounds n) Z
  ratioPrice xs B s S D Z w reads + if s = 0 then 0 else reserve n reads H

theorem radialPrice_bound (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (r B : ℕ)
    (w : Col V → ℚ) (hn : 0 < xs.length) (hb : B ≤ xs.length)
    (safe : PathSafe xs.length r w) :
    Bounded xs.length r w (radialPrice xs B)
      (perNode xs.length r + thresholdCap xs.length r + thresholdCap xs.length r +
        thresholdCap xs.length r + thresholdCap xs.length r) := by
  intro i s S D Z f depth hd scale path u le
  apply Nat.add_le_add (ratioPrice_bound all nd r B w hn hb i s S D Z f depth hd scale path u le)
  have old := slots_bound _ r w hn i s S D Z f depth hd scale path u le
  split
  · exact Nat.zero_le _
  next ne =>
    simp only [slots,ne,if_false] at old
    exact reserve_power (room_power hn scale (by omega) D hd f (safe i s f depth path)) (by omega)

omit [DecidableEq V] in
theorem radial_setup (xs : List V) (d : V → V → ℚ) (k K Z : ℕ) (hk : K ≤ xs.length+Z) :
    let m := (count K Z).1
    let H := room xs d m k Z
    setup xs.length k m K Z H ≤ H^6 := by
  intro m H
  obtain ⟨a,b,c,_,_,e⟩ := room_bounds xs d m k Z
  exact setup_le a b c (by omega)

#print axioms radialPrice_bound
#print axioms radial_setup
end CorrelationClustering.Astra.Exec
