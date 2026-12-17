import CorrelationClustering.AstraRatioGrids
import CorrelationClustering.AstraScaleRun

namespace CorrelationClustering.Astra.Exec
open LP Bits.Ratio
variable {V : Type*} [DecidableEq V] {xs : List V}

def ratioPrice (xs : List V) (B : ℕ) : Price V := fun s S D Z w reads =>
  let n := xs.length
  let k := rounds n
  let μ : ℚ := 1 / (128 * Z)
  let t : ℚ := 1 / (524288 * k * Z)
  scalePrice n B s S D Z w reads + match s with
    | 0 => 0
    | j+1 => (compute xs (distance w) S D μ (μ/256) t k (threshold B Z j)).2

theorem ratioPrice_bound (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (r B : ℕ)
    (w : Col V → ℚ) (hn : 0 < xs.length) (hb : B ≤ xs.length) :
    Bounded xs.length r w (ratioPrice xs B)
      (perNode xs.length r + thresholdCap xs.length r + thresholdCap xs.length r +
        thresholdCap xs.length r) := by
  intro i s S D Z f depth hd scale path u le
  apply Nat.add_le_add (scalePrice_bound _ _ _ w hn hb i s S D Z f depth hd scale path u le)
  cases s with
  | zero => exact Nat.zero_le _
  | succ s =>
    let n := xs.length
    let N := n+524288
    let H := N^(3*r+4)
    have two : 2 ≤ N := by unfold N; omega
    have grow : N ≤ H := Nat.le_self_pow (by omega) _
    have big : 16 ≤ H := (by unfold N; omega : 16 ≤ N).trans grow
    have base : n ≤ N := by unfold N; omega
    have size : 2*xs.length ≤ H := (Rate.times (Rate.small two) (Rate.small base)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have mult : 524288 ≤ N := by unfold N; omega
    obtain ⟨outer,_⟩ := grid_bound hn scale (by omega) D hd
    have a := Rate.times (Rate.times (Rate.small (show 16 ≤ N by omega))
      (Nat.pow_le_pow_left mult r)) (Nat.pow_le_pow_left base (2*r+2))
    have m := outer.trans (a.trans (show N^(1+r+(2*r+2)) ≤ H from
      Nat.pow_le_pow_right (by omega) (by omega)))
    have k := (rounds_le hn).trans (base.trans grow)
    have b := compute_spec all nd (distance f) S D (1/(128*Z)) ((1/(128*Z))/256) (1/(524288*rounds n*Z)) (rounds n)
      (threshold B Z s) big size k m
    have h : 2 ≤ H := by omega
    have p (j : ℕ) (hj : j ≤ H^2) : cap n j H ≤ H^30 :=
      Rate.plus h (Rate.times hj (le_refl (H^27)))
        (Rate.times (Rate.small (base.trans grow)) (Rate.times (Rate.small (base.trans grow)) (le_refl _)))
    have c := Rate.plus h (p _ (m.trans (Nat.le_self_pow (by decide) _)))
      (Rate.times (Rate.small k) (p _ (Rate.times (Rate.small h) (Rate.small k))))
    have bound : H^32 = thresholdCap n r := by
      unfold H N thresholdCap
      rw [← pow_mul,show (3*r+4)*32 = 96*r+128 by ring]
    exact b.2.trans (c.trans_eq bound)

#print axioms ratioPrice_bound
end CorrelationClustering.Astra.Exec
