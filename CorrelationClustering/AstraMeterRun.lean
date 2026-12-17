import CorrelationClustering.AstraRepWords
import CorrelationClustering.AstraTrafficRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Interface for charging a replacement layer without reproving driver bounds. -/
def costRefines (cap : ℕ → ℕ) (m : ℕ) (a b : Result (Fin n)) :=
  a.1 = b.1 ∧ a.2 ≤ cap m * b.2

structure LayerMeter (n : ℕ) where
  cap : ℕ → ℕ
  small : ∀ m, cap m ≤ (m+2)^14
  step : List (Fin n) → (Fin n → Fin n → ℚ × ℕ) → Finset (Fin n) → ℕ → ℕ → ℕ → ℕ → ℕ →
    (Finset (Fin n) → Result (Fin n)) → Resume (Fin n) → Result (Fin n)
  valid : ∀ {xs : List (Fin n)} (_all : ∀ i, i ∈ xs) (_nd : xs.Nodup)
      (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
      {f g : Finset (Fin n) → Result (Fin n)} {next old : Resume (Fin n)}
      (fee : ℕ → ℕ → ℕ) (_pos : ∀ i j, 1+k ≤ fee i j)
      (_hc : ∀ P, costRefines cap xs.length (f P) (g P))
      (_hn : ∀ A qs tree, costRefines cap xs.length (next A qs tree) (old A qs tree)),
      costRefines cap xs.length (step xs get S m u L k M f next)
        (indexedLayer xs get S m u L k M g old fee).1

def meterExecute (ops : LayerMeter n) (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → Result (Fin n)
  | 0, _, _, _, _ => (id,0)
  | r+1, S, K, Z, w =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    ops.step xs get S m p.1 p.2.1 k M
      (fun P => meterExecute ops xs B k r P p.2.1 p.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        meterExecute ops xs B k r A l p.2.2 (Mix.prepare xs w d tree l).1)

theorem meterExecute_spec (ops : LayerMeter n) {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    costRefines ops.cap xs.length (meterExecute ops xs B k s S K Z w) (indexedExecute xs B k s S K Z w) := by
  induction s generalizing S K Z w with
  | zero => simp [costRefines,meterExecute,indexedExecute]
  | succ r ih =>
    rw [meterExecute,indexedExecute]
    apply ops.valid all nd
    · intro i j
      have : k ≤ k*(2*k) := by
        cases k with
        | zero => simp
        | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    · exact fun P => ih P _ _ w
    · intro A qs tree
      refine ⟨(ih A _ _ _).1,?_⟩
      exact (ih A _ _ _).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

#print axioms meterExecute_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def meterFinish (ops : LayerMeter n) (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  meterExecute ops xs B p.1 r xs.toFinset 1 p.2 read

theorem meterFinish_spec (ops : LayerMeter n) (B r : ℕ) (read : Query (Fin n)) :
    costRefines ops.cap n (meterFinish ops B r read) (indexedFinish (List.finRange n) B r read) := by
  have t := meterExecute_spec ops (by simp) (List.nodup_finRange n) B
    (startWord (List.finRange n).length r).1.1 r (List.finRange n).toFinset
    1 (startWord (List.finRange n).length r).1.2 read
  simp only [costRefines,meterFinish,indexedFinish,List.length_finRange] at t ⊢
  exact ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

#print axioms meterFinish_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def meterDispatch (ops : LayerMeter n) [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  match (searchDB db r h n le_rfl).1 with
  | none => (id,0)
  | some a =>
    if n = 0 then (id,0)
    else if a.B = 0 then ((Mix.zero (List.finRange n) a.read).1,0)
    else meterFinish ops a.B r a.read

theorem meterDispatch_spec (ops : LayerMeter n) [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    costRefines ops.cap n (meterDispatch ops db r h) (indexedDispatch db r h) := by
  dsimp only [meterDispatch,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some a =>
    by_cases hn : n = 0
    · simp [hn,costRefines]
    by_cases hz : a.B = 0
    · simp [hz,hn,costRefines]
    simp only [hz,hn,if_false,costRefines]
    have t := meterFinish_spec ops a.B r a.read
    exact ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩

#print axioms meterDispatch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def meterDriver (ops : LayerMeter n) (G : SignedGraph (Fin n)) (r : ℕ) :=
  @meterDispatch n ops (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem meterDriver_spec (ops : LayerMeter n) (G : SignedGraph (Fin n)) (r : ℕ) :
    costRefines ops.cap n (meterDriver ops G r) (indexedRun G r) := by
  have t := @meterDispatch_spec n ops (binaryEq n) (reload G r).1 r (reload_aligned G r)
  refine ⟨t.1,t.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  dsimp only [indexedRun]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))

#print axioms meterDriver_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
