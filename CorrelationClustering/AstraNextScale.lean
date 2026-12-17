import CorrelationClustering.AstraScaleInit
import CorrelationClustering.AstraRootRun

namespace CorrelationClustering.Astra.Exec
open LP
namespace Bits

def scaleWord (k Z : ℕ) :=
  let μ := (Code.lit 128 * Code.lit Z).run
  let l := (Code.lit 524288 * Code.lit k * Code.lit Z).run
  let h := (Code.lit k * Code.lit k * Code.lit Z).run
  ((μ.1,l.1,h.1),μ.2+l.2+h.2)

theorem scaleWord_eq (k Z : ℕ) :
    (scaleWord k Z).1 = (128*Z,lightZ k Z,heavyZ k Z) := by
  simp [scaleWord,Code.run_val,lightZ,heavyZ,sq]

theorem scaleWord_cost {n r i Z : ℕ} (hn : 0 < n) (scale : ScaleAt n r i Z) (hi : i ≤ r) :
    (scaleWord (rounds n) Z).2 ≤ thresholdCap n r := by
  let N := n+524288
  let H := N^(3*r+4)
  have two : 2 ≤ N := by unfold N; omega
  have base : n ≤ N := by unfold N; omega
  have big : 524288 ≤ N := by unfold N; omega
  have grow : N ≤ H := Nat.le_self_pow (by omega) _
  have a := Rate.times (Rate.small big) (Rate.raise (Rate.small base) 2)
  have b := Rate.raise (Rate.times (Rate.small two) (Rate.small base)) 2
  have hz : Z ≤ H := (scale_bound hn scale).trans
    ((Rate.times (Rate.raise a i) b).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have twoH := two.trans grow
  have k := Code.leaf twoH ((rounds_le hn).trans (base.trans grow))
  have z := Code.leaf twoH hz
  have μ := ((Code.leaf twoH (by omega : 128 ≤ H)).mul z).cost.2
  have l := (((Code.leaf twoH (big.trans grow)).mul k).mul z).cost.2
  have h := ((k.mul k).mul z).cost.2
  have cost : (scaleWord (rounds n) Z).2 ≤ H^32 :=
    (Rate.plus twoH (Rate.plus twoH μ l) h).trans (Nat.pow_le_pow_right (by omega) (by decide))
  unfold H at cost
  rw [← pow_mul,show (3*r+4)*32 = 96*r+128 by ring] at cost
  exact cost
end Bits

def scalePrice {V : Type*} (n B : ℕ) : Price V := fun s S D Z w reads =>
  rootPrice n B s S D Z w reads + if s = 0 then 0 else (Bits.scaleWord (rounds n) Z).2

theorem scalePrice_bound {V : Type*} [DecidableEq V] (n r B : ℕ) (w : Col V → ℚ)
    (hn : 0 < n) (hb : B ≤ n) :
    Bounded n r w (scalePrice n B) (perNode n r + thresholdCap n r + thresholdCap n r) := by
  intro i s S D Z f depth hd scale path u le
  apply Nat.add_le_add (rootPrice_bound n r B w hn hb i s S D Z f depth hd scale path u le)
  split
  · exact Nat.zero_le _
  · exact Bits.scaleWord_cost hn scale (by omega)

#print axioms Bits.scaleWord_cost
#print axioms scalePrice_bound
end CorrelationClustering.Astra.Exec
