import CorrelationClustering.AstraRadialLayer
import CorrelationClustering.AstraRadialPrice

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

/-- K is the denominator of the current diameter. The grid code uses
only natural ticks, including on both kinds of recursive call. -/
def radialEval (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℕ → ℕ → Query V → Result V
  | 0, _, _, _, _ => (id,1)
  | r+1, S, K, Z, w =>
    let p := Bits.scaleWord k Z
    let m := (Bits.Radial.count K Z).1
    let tab := readMatrix xs w
    let d := tab.1
    let u := Bits.thresholdWord B Z r
    let n := xs.length
    let H := Bits.Radial.room xs d m k Z
    radialLayer xs d S m p.1.1 p.1.2.1 k u.1
      (fun P => radialEval xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs =>
        let l := qs.toFinset.card
        let tr := fastTree xs d qs
        (radialEval xs B k r A l p.1.2.2 (queryStep w d tr.1 l),tr.2))
      (fun g c => 1+n*n+m+k*(2*k)+(tab.2+g)+u.2+p.2+c+
        Bits.Radial.reserve n (tab.2+g) H)

theorem radialEval_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (B s : ℕ) (S : Finset V)
    (K Z : ℕ) (read : Query V) :
    radialEval xs B (rounds xs.length) s S K Z read =
      evalReads xs B (radialPrice xs B) s S (1/K) Z read := by
  induction s generalizing S K Z read with
  | zero => simp [radialEval,evalReads,radialPrice,ratioPrice,scalePrice,rootPrice,slots]
  | succ s ih =>
    have μ : ((128*Z : ℕ) : ℚ) = 128 * (Z : ℚ) := by push_cast; rfl
    have t : (lightZ (rounds xs.length) Z : ℚ) = 524288 * (rounds xs.length : ℚ) * (Z : ℚ) := by
      unfold lightZ
      push_cast
      rfl
    have k : 0 < rounds xs.length := by unfold rounds; omega
    simp only [radialEval,evalReads,ih,Bits.thresholdWord_eq,readMatrix_eq all,
      Bits.scaleWord_eq,radialLayer_eq all nd _ _ _ _ _ _ k]
    simp only [radialPrice,ratioPrice,scalePrice,rootPrice,slots,Nat.succ_ne_zero,if_false,μ,t,
      (Bits.Radial.count_spec K Z).1,Bits.Radial.count_value]

#print axioms radialEval_eq
end CorrelationClustering.Astra.Exec
