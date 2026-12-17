import CorrelationClustering.AstraMeasuredRoom
import CorrelationClustering.AstraTraceAny

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def indexedExecute (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → Result (Fin n)
  | 0, _, _, _, _ => (id,1)
  | r+1, S, K, Z, w =>
    let p := scaleWord k Z
    let m := (count K Z).1
    let tab := meterMatrix xs w
    let d := fun i j => (tab.1 i j).1
    let u := thresholdWord B Z r
    let n := xs.length
    let H := (measuredRoom xs tab.1 m k Z).1
    (indexedLayer xs tab.1 S m p.1.1 p.1.2.1 k u.1
      (fun P => indexedExecute xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        let a := Mix.prepare xs w d tree l
        payList (indexedExecute xs B k r A l p.1.2.2 a.1) a.2)
      (fun g c => 1+n*n+m+k*(2*k)+g+u.2+p.2+c+reserve n g H+tab.2)).1

theorem indexedExecute_eq {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) (hk : K ≤ xs.length + Z) :
    indexedExecute xs B k s S K Z w = Mix.execute xs B k s S K Z w := by
  induction s generalizing S K Z w with
  | zero => rfl
  | succ r ih =>
    have step (M) (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
        (fee : ℕ → ℕ → ℕ) :=
      (indexed_allowance all nd w S K Z k M child next fee hk).1
    have hh (qs : List (Fin n)) (A : Finset (Fin n)) (w' : Query (Fin n)) :=
      ih A qs.toFinset.card (scaleWord k Z).1.2.2 w'
        ((Ratio.size_bound all qs.toFinset).trans (Nat.le_add_right _ _))
    have small (P : Finset (Fin n)) :=
      ih P (scaleWord k Z).1.2.1 (scaleWord k Z).1.2.1 w (Nat.le_add_left _ _)
    have eq := (meterMatrix_spec xs w).1
    have ed := congrArg Prod.fst eq
    have ec := congrArg Prod.snd eq
    dsimp only at ed ec
    simp only [indexedExecute,Mix.execute,step,(measuredRoom_spec all w _ _ _).1,ed,ec,small,hh]
    rfl

#print axioms indexedExecute_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix

private def defaultEq (n : ℕ) : DecidableEq (Fin n) := inferInstance

def indexedFinish {n : ℕ} (xs : List (Fin n)) (B r : ℕ) (read : Query (Fin n)) :=
  let p := startWord xs.length r
  let z := indexedExecute xs B p.1.1 r xs.toFinset 1 p.1.2 read
  (z.1,z.2+p.2)

theorem indexedFinish_eq {n : ℕ} [inst : DecidableEq (Fin n)] (hn : n ≠ 0) (B r : ℕ)
    (read : Query (Fin n)) :
    indexedFinish (List.finRange n) B r read = Mix.finish (List.finRange n) B r read := by
  rw [Subsingleton.elim inst (defaultEq n)]
  dsimp only [indexedFinish,Mix.finish]
  rw [indexedExecute_eq (by simp) (List.nodup_finRange n) _ _ _ _ _ _ _ (by
    simp only [List.length_finRange]
    omega)]

#print axioms indexedFinish_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open Mix

def indexedDispatch {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  let z := searchDB db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some a =>
    if n = 0 then (id,z.2)
    else
      let xs := List.finRange n
      let out := if a.B = 0 then Mix.zero xs a.read else indexedFinish xs a.B r a.read
      (out.1,z.2+out.2)

theorem indexedDispatch_eq {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    indexedDispatch db r h = Mix.dispatch db r h := by
  dsimp only [indexedDispatch,Mix.dispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => rfl
  | some a =>
    by_cases hn : n = 0
    · simp only [hn,if_true]
    · simp only [indexedFinish_eq hn]

#print axioms indexedDispatch_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def indexedRun {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Result (Fin n) :=
  let db := reload G r
  let z := @indexedDispatch n (binaryEq n) db.1 r (reload_aligned G r)
  (z.1,(z.2+db.2)*(vertexFee n+2*n.size))

theorem indexedRun_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    indexedRun G r = binaryRun G r := by
  simp only [indexedRun,binaryRun,indexedDispatch_eq]

#print axioms indexedRun_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

/-- Interface for FullBitRuntime: memory and control costs at most A·binaryWork^e
(e ≥ 1) keep the approximation and a runtime of (A+1)·(n^(1600720/min ε 1))^e. -/
theorem indexed_bit_shape {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (one : 1 ≤ e)
    (hA : ∀ r, extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := indexedRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((a.2 + extra r : ℕ) : ℝ) ≤ (A+1) * ((n : ℝ)^(1600720/δ))^e) := by
  simp only [indexedRun_eq]
  simpa only [traceRun_eq] using full_bit_shape G ε he q extra A e one hA

#print axioms indexed_bit_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
