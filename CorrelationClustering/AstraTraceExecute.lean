import CorrelationClustering.AstraLayerTrace
import CorrelationClustering.AstraWindowPath

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {V : Type*} [DecidableEq V]

theorem layer_reserve {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (S : Finset V) (K Z k M : ℕ)
    (child : Finset V → Result V) (next : Resume V) (fee : ℕ → ℕ → ℕ)
    (hk : K ≤ xs.length+Z) :
    let m := (count K Z).1
    let p := (scaleWord k Z).1
    let a := meterLayer xs d S m p.1 p.2.1 k M child next fee
    a.1 = radialLayer xs d S m p.1 p.2.1 k M child (treeChild xs d next) fee ∧
    windowBill xs d S K Z k M + a.2.2 ≤ reserve xs.length a.2.1 (room xs d m k Z) := by
  simp only [scaleWord_eq]
  obtain ⟨eq,u⟩ := meterLayer_spec all nd d S (count K Z).1 k Z M child next fee
  exact ⟨eq,Nat.add_le_add (windowBill_le xs d S K Z k M hk) u⟩

open LP Mix


def traceExecute (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℕ → ℕ → Query V → Result V
  | 0, _, _, _, _ => (id,1)
  | r+1, S, K, Z, w =>
    let p := scaleWord k Z
    let m := (count K Z).1
    let tab := readMatrix xs w
    let d := tab.1
    let u := thresholdWord B Z r
    let n := xs.length
    let H := room xs d m k Z
    (meterLayer xs d S m p.1.1 p.1.2.1 k u.1
      (fun P => traceExecute xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        let a := Mix.prepare xs w d tree l
        payList (traceExecute xs B k r A l p.1.2.2 a.1) a.2)
      (fun g c => 1+n*n+m+k*(2*k)+g+u.2+p.2+c+reserve n g H+tab.2)).1

theorem traceExecute_eq {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset V) (K Z : ℕ) (w : Query V) (hk : K ≤ xs.length + Z) :
    traceExecute xs B k s S K Z w = Mix.execute xs B k s S K Z w := by
  induction s generalizing S K Z w with
  | zero => rfl
  | succ r ih =>
    have step (d : V → V → ℚ) (M) (child : Finset V → Result V) (next : Resume V)
        (fee : ℕ → ℕ → ℕ) :=
      (layer_reserve all nd d S K Z k M child next fee hk).1
    have hh (qs : List V) (A : Finset V) (w' : Query V) :=
      ih A qs.toFinset.card (scaleWord k Z).1.2.2 w'
        ((Ratio.size_bound all qs.toFinset).trans (Nat.le_add_right _ _))
    have small (P : Finset V) :=
      ih P (scaleWord k Z).1.2.1 (scaleWord k Z).1.2.1 w (Nat.le_add_left _ _)
    simp only [traceExecute,Mix.execute,step,small,hh]
    rfl

open LP Mix

def traceFinish {V : Type*} [DecidableEq V] (xs : List V) (B r : ℕ) (read : Query V) :=
  let p := startWord xs.length r
  let z := traceExecute xs B p.1.1 r xs.toFinset 1 p.1.2 read
  (z.1,z.2+p.2)

theorem traceFinish_eq {n : ℕ} [DecidableEq (Fin n)] (hn : n ≠ 0) (B r : ℕ)
    (read : Query (Fin n)) :
    traceFinish (List.finRange n) B r read = Mix.finish (List.finRange n) B r read := by
  dsimp only [traceFinish,Mix.finish]
  rw [traceExecute_eq (by simp) (List.nodup_finRange n) _ _ _ _ _ _ _ (by
    simp only [List.length_finRange]
    omega)]

open Mix

def traceDispatch {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  let z := searchDB db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some a =>
    if n = 0 then (id,z.2)
    else
      let xs := List.finRange n
      let out := if a.B = 0 then Mix.zero xs a.read else traceFinish xs a.B r a.read
      (out.1,z.2+out.2)

theorem traceDispatch_eq {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    traceDispatch db r h = Mix.dispatch db r h := by
  dsimp only [traceDispatch,Mix.dispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => rfl
  | some a =>
    by_cases hn : n = 0
    · simp only [hn,if_true]
    · simp only [traceFinish_eq hn]

def traceRun {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Result (Fin n) :=
  let db := reload G r
  let z := @traceDispatch n (binaryEq n) db.1 r (reload_aligned G r)
  (z.1,(z.2+db.2)*(vertexFee n+2*n.size))

theorem traceRun_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    traceRun G r = binaryRun G r := by
  simp only [traceRun,binaryRun,traceDispatch_eq]

theorem trace_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let a := traceRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → a.2 ≤ binaryWork G r ∧ binaryWork G r ≤ n^(800360*⌈1/ε⌉₊)) := by
  simp only [traceRun_eq]
  exact binary_fin G ε he q

#print axioms layer_reserve
#print axioms traceExecute_eq
#print axioms traceFinish_eq
#print axioms traceDispatch_eq
#print axioms traceRun_eq
#print axioms trace_fin
end CorrelationClustering.Astra.Exec.Bits.Radial
