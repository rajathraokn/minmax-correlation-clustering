import CorrelationClustering.AstraRatioPrice

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def ratioLayer (xs : List V) (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ)
    (light : Finset V → Result V) (heavy : Heavy V) (fee : ℕ → ℕ) : Result V :=
  let grid := Bits.Ratio.compute xs d S D μ R t k M
  let prepared := grid.1
  let out := prepared.1.1
  let U := out.2
  let ps := prepared.1.2
  let tab := runJobs xs U ps light
  let H := U.filter (fun v => tab.1 v = blank ps)
  let pack := packCount (fun a b => decide (d a b ≤ 2*R)) (enumerate xs H)
  let b := branch xs H pack.1 heavy
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1)
  let joined := joinTable xs d S U μ out.1 f.1
  let work := tab.2.2 + pack.2 + b.2 + f.2 + joined.2
  (joined.1, fee (prepared.2+work) + grid.2 + tab.2.1 + b.1.2)

theorem ratioLayer_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (d : V → V → ℚ)
    (S : Finset V) (D μ R t : ℚ) (k M : ℕ) (light : Finset V → Result V)
    (heavy : Heavy V) (fee : ℕ → ℕ) :
    ratioLayer xs d S D μ R t k M light heavy fee =
    layer xs d S D μ R t k M light heavy
      (fun z => fee z + (Bits.Ratio.compute xs d S D μ R t k M).2) := by
  let H := 16+2*xs.length+k+⌊D/(32*μ)⌋₊
  have eq := (Bits.Ratio.compute_spec all nd d S D μ R t k M
    (by unfold H; omega : 16 ≤ H) (by unfold H; omega) (by unfold H; omega) (by unfold H; omega)).1
  simp only [ratioLayer,layer,eq]

def ratioEval (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℚ → ℕ → Query V → Result V
  | 0, S, D, Z, w => (id,slots xs.length 0 S D Z (values w) 0)
  | r+1, S, D, Z, w =>
    let p := Bits.scaleWord k Z
    let μ : ℚ := 1 / (p.1.1 : ℚ)
    let t : ℚ := 1 / (p.1.2.1 : ℚ)
    let tab := readMatrix xs w
    let d := tab.1
    let u := Bits.thresholdWord B Z r
    ratioLayer xs d S D μ (μ/256) t k u.1
      (fun P => ratioEval xs B k r P t p.1.2.1 w)
      (fun H qs =>
        let K := qs.toFinset.card
        let tr := fastTree xs d qs
        (ratioEval xs B k r H (1/K) p.1.2.2 (queryStep w d tr.1 K),tr.2))
      (fun g => slots xs.length (r+1) S D Z (values w) (tab.2+g) + u.2 + p.2)

theorem ratioEval_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (B s : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (read : Query V) :
    ratioEval xs B (rounds xs.length) s S D Z read =
      evalReads xs B (ratioPrice xs B) s S D Z read := by
  induction s generalizing S D Z read with
  | zero => simp [ratioEval,evalReads,ratioPrice,scalePrice,rootPrice]
  | succ s ih =>
    have μ : ((128*Z : ℕ) : ℚ) = 128 * (Z : ℚ) := by push_cast; rfl
    have t : (lightZ (rounds xs.length) Z : ℚ) = 524288 * (rounds xs.length : ℚ) * (Z : ℚ) := by
      unfold lightZ
      push_cast
      rfl
    simp only [ratioEval,evalReads,ih,Bits.thresholdWord_eq,ratioLayer_eq all nd,readMatrix_eq all,ratioPrice,
      scalePrice,rootPrice,
      Bits.scaleWord_eq,Nat.succ_ne_zero,if_false,μ,t]

#print axioms ratioLayer_eq
#print axioms ratioEval_eq
end CorrelationClustering.Astra.Exec
