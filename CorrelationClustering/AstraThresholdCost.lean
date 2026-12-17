import CorrelationClustering.AstraSqrtBits

namespace CorrelationClustering.Astra.Exec
open LP

theorem Bits.thresholdWord_cost {H B Z s : ℕ} (big : 4 ≤ H) (hb : B ≤ H)
    (hz : Z ≤ H) (hs : s ≤ H) : (thresholdWord B Z s).2 ≤ H^32 := by
  have two : 2 ≤ H := by omega
  have code : Code.Fits H (thresholdCode B Z s) 7 :=
    ((Code.leaf two hb).pow two).mul ((Code.leaf two hz).pow hs)
  let x := (thresholdCode B Z s).run.1
  have fit : x < 2^x.size := Nat.size_le.mp le_rfl
  have len : x.size ≤ H^7 := by
    unfold x
    rw [Code.run_val]
    exact (Nat.size_le.mpr (Code.digits _)).trans code.le
  have one : 1 ≤ H^0 := by simp
  have d := Rate.plus two len len
  have step := Rate.plus two (Rate.plus two
    (Rate.times len (Rate.plus two d one)) d) (Rate.small big)
  have tail := (rootBits_spec _ _ fit).2.trans (Rate.times len step)
  exact (Rate.plus two (Rate.plus two code.cost.2 len) tail).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

def thresholdCap (n r : ℕ) := (n+524288)^(96*r+128)

theorem threshold_path {n r i s Z B : ℕ} (hn : 0 < n) (hb : B ≤ n)
    (scale : ScaleAt n r i Z) (depth : i+s ≤ r) :
    (Bits.thresholdWord B Z s).2 ≤ thresholdCap n r := by
  let N := n+524288
  let H := N^(3*r+4)
  have two : 2 ≤ N := by unfold N; omega
  have base : n ≤ N := by unfold N; omega
  have big : 524288 ≤ N := by unfold N; omega
  have grow : N ≤ H := (Rate.small (le_refl N)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have a := Rate.times (Rate.small big) (Rate.raise (Rate.small base) 2)
  have b := Rate.raise (Rate.times (Rate.small two) (Rate.small base)) 2
  have hz : Z ≤ H := (scale_bound hn scale).trans
    ((Rate.times (Rate.raise a i) b).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hs : s ≤ H := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left two s).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h := Bits.thresholdWord_cost ((by omega : 4 ≤ N).trans grow)
    (hb.trans (base.trans grow)) hz hs
  unfold H at h
  rw [← pow_mul,show (3*r+4)*32 = 96*r+128 by ring] at h
  exact h

def rootPrice {V : Type*} (n B : ℕ) : Price V := fun s S D Z w reads =>
  slots n s S D Z w reads + match s with
    | 0 => 0
    | k+1 => (Bits.thresholdWord B Z k).2

theorem rootPrice_bound {V : Type*} [DecidableEq V] (n r B : ℕ) (w : Col V → ℚ)
    (hn : 0 < n) (hb : B ≤ n) :
    Bounded n r w (rootPrice n B) (perNode n r + thresholdCap n r) := by
  intro i s S D Z f depth hd scale path u le
  have old := slots_bound n r w hn i s S D Z f depth hd scale path u le
  apply Nat.add_le_add old
  cases s with
  | zero => exact Nat.zero_le _
  | succ k => exact threshold_path hn hb scale (by omega : i+k ≤ r)

#print axioms Bits.thresholdWord_cost
#print axioms threshold_path
#print axioms rootPrice_bound
end CorrelationClustering.Astra.Exec
