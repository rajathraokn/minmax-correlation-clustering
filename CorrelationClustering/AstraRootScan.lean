import CorrelationClustering.AstraThresholdCost

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def evalRoots (xs : List V) (B : ℕ) :
    ℕ → Finset V → ℚ → ℕ → Query V → Result V
  | 0, S, D, Z, w => (id,slots xs.length 0 S D Z (values w) 0)
  | r+1, S, D, Z, w =>
    let k := rounds xs.length
    let μ : ℚ := 1 / (128 * Z)
    let t : ℚ := 1 / (524288 * k * Z)
    let tab := readMatrix xs w
    let d := tab.1
    let u := Bits.thresholdWord B Z r
    layer xs d S D μ (μ/256) t k u.1
      (fun P => evalRoots xs B r P t (lightZ k Z) w)
      (fun H qs =>
        let K := qs.toFinset.card
        let tr := fastTree xs d qs
        (evalRoots xs B r H (1/K) (heavyZ k Z) (queryStep w d tr.1 K),tr.2))
      (fun g => slots xs.length (r+1) S D Z (values w) (tab.2+g) + u.2)

theorem evalRoots_eq (xs : List V) (B s : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (read : Query V) :
    evalRoots xs B s S D Z read = evalReads xs B (rootPrice xs.length B) s S D Z read := by
  induction s generalizing S D Z read with
  | zero => rfl
  | succ s ih => simp only [evalRoots,evalReads,ih,Bits.thresholdWord_eq,rootPrice]

theorem root_scan (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (B r : ℕ) (w : Col V → ℚ)
    (hn : 0 < xs.length) (hb : B ≤ xs.length) :
    let Z := (rootA xs.length r)^2
    let out := evalRoots xs B r xs.toFinset 1 Z (fun c => (w c,1))
    out.1 = program xs B (rounds xs.length) r xs.toFinset 1 Z w ∧
    out.2 ≤ (xs.length+2)^r * (perNode xs.length r + thresholdCap xs.length r) := by
  dsimp only
  rw [evalRoots_eq]
  exact root_eval all nd B r w _ _ (rootPrice_bound _ _ _ w hn hb)

#guard (Bits.rootBits 9 255).1 == 15
#guard (Bits.rootBits 9 256).1 == 16
#guard (Bits.rootBits 9 257).1 == 16
#guard (Bits.rootBits 0 0).1 == 0
#guard (Bits.thresholdWord 2 3 3).1 == 10
#guard (Bits.thresholdWord 5 0 0).1 == 5

#print axioms evalRoots_eq
#print axioms root_scan
end CorrelationClustering.Astra.Exec
