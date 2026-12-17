import CorrelationClustering.AstraNextScale

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def evalScale (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℚ → ℕ → Query V → Result V
  | 0, S, D, Z, w => (id,slots xs.length 0 S D Z (values w) 0)
  | r+1, S, D, Z, w =>
    let p := Bits.scaleWord k Z
    let μ : ℚ := 1 / (p.1.1 : ℚ)
    let t : ℚ := 1 / (p.1.2.1 : ℚ)
    let tab := readMatrix xs w
    let d := tab.1
    let u := Bits.thresholdWord B Z r
    layer xs d S D μ (μ/256) t k u.1
      (fun P => evalScale xs B k r P t p.1.2.1 w)
      (fun H qs =>
        let K := qs.toFinset.card
        let tr := fastTree xs d qs
        (evalScale xs B k r H (1/K) p.1.2.2 (queryStep w d tr.1 K),tr.2))
      (fun g => slots xs.length (r+1) S D Z (values w) (tab.2+g) + u.2 + p.2)

theorem evalScale_eq (xs : List V) (B s : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (read : Query V) :
    evalScale xs B (rounds xs.length) s S D Z read =
      evalReads xs B (scalePrice xs.length B) s S D Z read := by
  induction s generalizing S D Z read with
  | zero => rfl
  | succ s ih =>
    have μ : ((128*Z : ℕ) : ℚ) = 128 * (Z : ℚ) := by push_cast; rfl
    have t : (lightZ (rounds xs.length) Z : ℚ) = 524288 * (rounds xs.length : ℚ) * (Z : ℚ) := by
      unfold lightZ
      push_cast
      rfl
    simp only [evalScale,evalReads,ih,Bits.thresholdWord_eq,scalePrice,rootPrice,
      Bits.scaleWord_eq,Nat.succ_ne_zero,if_false,μ,t]

def scaleScan (xs : List V) (B r : ℕ) (w : Col V → ℚ) :=
  let p := Bits.startWord xs.length r
  let z := evalScale xs B p.1.1 r xs.toFinset 1 p.1.2 (fun c => (w c,1))
  (z.1,z.2+p.2)

def scaleCap (n r : ℕ) := (n+2)^r * (perNode n r + thresholdCap n r + thresholdCap n r)
  + (n+524288)^(40*r+40)

theorem scaleScan_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (B r : ℕ) (w : Col V → ℚ)
    (hn : 0 < xs.length) (hb : B ≤ xs.length) :
    let out := scaleScan xs B r w
    out.1 = (evalRoots xs B r xs.toFinset 1 ((rootA xs.length r)^2) (fun c => (w c,1))).1 ∧
    out.2 ≤ scaleCap xs.length r := by
  obtain ⟨eq,le⟩ := Bits.startWord_spec xs.length r
  have a := root_eval all nd B r w _ _ (scalePrice_bound _ _ _ w hn hb)
  simp only [scaleScan,eq,evalScale_eq]
  exact ⟨a.1.trans (root_scan all nd B r w hn hb).1.symm,Nat.add_le_add a.2 le⟩

#print axioms evalScale_eq
#print axioms scaleScan_spec
end CorrelationClustering.Astra.Exec
