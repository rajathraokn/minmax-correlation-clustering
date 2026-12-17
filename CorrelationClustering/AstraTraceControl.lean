import CorrelationClustering.AstraTraceExecute
import CorrelationClustering.AstraIndexedTree
import CorrelationClustering.AstraControlRun

/- The control formulas below are accounting bounds. Connecting every charge
to an execution event remains a separate obligation. -/

namespace CorrelationClustering.Astra.Exec
open Bits.Counter

theorem counted_trace {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    let k := (Bits.Radial.traceRun G r).2 + pivotTransfers G r + allStates G r + seedFee n r
    let z := count k []
    value z.1 = k ∧ k + z.2 + z.1.length ≤ binaryWork G r := by
  intro k z
  obtain ⟨eq,le⟩ := count_bound k
  have w : binaryWork G r = k * 4 := by
    simp only [binaryWork,k,Bits.Radial.traceRun_eq]
  exact ⟨eq,by simp only [z]; omega⟩

#print axioms counted_trace
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V]

/-- Traversal of enumerate: one frame and one membership test per element, one
fresh cell per kept element, and a final frame. -/
def meterEnumerate (mem : V → Bool × ℕ) : List V → List V × ℕ
  | [] => ([],1)
  | x :: xs =>
    let z := mem x
    let t := meterEnumerate mem xs
    (if z.1 then x :: t.1 else t.1,z.2+2+t.2)

theorem meterEnumerate_spec (S : Finset V) (mem : V → Bool × ℕ) (C : ℕ)
    (h : ∀ v, (mem v).1 = decide (v ∈ S) ∧ (mem v).2 ≤ C) (xs : List V) :
    (meterEnumerate mem xs).1 = enumerate xs S ∧
    (meterEnumerate mem xs).2 ≤ xs.length*(C+2)+1 := by
  induction xs with
  | nil => simp [meterEnumerate,enumerate]
  | cons x xs ih =>
    obtain ⟨e,u⟩ := ih
    obtain ⟨hm,hc⟩ := h x
    constructor
    · unfold enumerate at e ⊢
      simp only [meterEnumerate,hm,List.filter_cons,e]
    · simp only [meterEnumerate,List.length_cons,Nat.succ_mul]
      omega

#print axioms meterEnumerate_spec
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
variable {α : Type*}

open List.MergeSort.Internal

/-- Frames and fresh cells of sortCount. Each call is one frame. A split walks and
copies the first (n+1)/2 cells and shares the rest. A merge uses one frame and one
cell per comparison plus a final frame, and shares the remaining tail. -/
def sortControl (le : α → α → Bool) : ℕ → List α → ℕ
  | 0, _ => 1
  | _+1, [] => 1
  | _+1, [_] => 1
  | k+1, x :: y :: xs =>
    let halves := splitInTwo ⟨x :: y :: xs,rfl⟩
    let l := sortCount le k halves.1.1
    let r := sortCount le k halves.2.1
    sortControl le k halves.1.1 + sortControl le k halves.2.1 +
      (2*(mergeCount le l.1 r.1).2 + 1) + ((x :: y :: xs).length + 2)

theorem sortControl_le (le : α → α → Bool) (k : ℕ) (xs : List α) :
    sortControl le k xs ≤ 3*(sortCount le k xs).2 + 1 := by
  induction k generalizing xs with
  | zero => simp [sortControl]
  | succ k ih =>
    match xs with
    | [] => simp [sortControl]
    | [a] => simp [sortControl]
    | x :: y :: tail =>
      have a := ih (splitInTwo ⟨x :: y :: tail,rfl⟩).1.1
      have b := ih (splitInTwo ⟨x :: y :: tail,rfl⟩).2.1
      simp only [sortControl,sortCount,List.length_cons] at a b ⊢
      omega

#print axioms sortControl_le
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
variable {α : Type*}

theorem sortCount_floor (le : α → α → Bool) (xs : List α) (two : 2 ≤ xs.length) :
    xs.length ≤ (sortCount le xs.length xs).2 := by
  rcases xs with _ | ⟨x,_ | ⟨y,tail⟩⟩
  · simp at two
  · simp at two
  · simp only [List.length_cons,sortCount]
    omega

#print axioms sortCount_floor
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V]

/-- Frames and fresh cells of sweep. One frame per pair and a final frame. A merge
builds a new representative table of |xs| cells and inserts one edge, which walks
the current forest and adds one cell. -/
def sweepControl (xs : List V) : List (V × V) → Finset (Sym2 V) → (V → V) → ℕ
  | [], _, _ => 1
  | (a,b) :: ps, F, rep =>
    if rep a = rep b then 1 + sweepControl xs ps F rep
    else 1 + xs.length + (F.card + 1) +
      sweepControl xs ps (insert s(a,b) F) (memo xs (mergeRep rep a b) id)

theorem sweepControl_le {xs : List V} (all : ∀ x, x ∈ xs) (Q : Finset V)
    (ps : List (V × V)) (F : Finset (Sym2 V)) (rep : V → V)
    (mem : ∀ q ∈ ps, q.1 ∈ Q ∧ q.2 ∈ Q) (inv : KruskalInv Q F rep) :
    sweepControl xs ps F rep ≤ (sweep xs ps F rep).2 + 1 := by
  have hQ : Q.card ≤ xs.length :=
    (Finset.card_le_card (fun x _ => List.mem_toFinset.mpr (all x))).trans
      (List.toFinset_card_le xs)
  induction ps generalizing F rep with
  | nil => simp [sweepControl,sweep]
  | cons q ps ih =>
    obtain ⟨a,b⟩ := q
    have tail := fun p hp => mem p (List.mem_cons_of_mem _ hp)
    obtain ⟨ha,hb⟩ : a ∈ Q ∧ b ∈ Q := mem (a,b) List.mem_cons_self
    rw [sweepControl,sweep]
    simp only [memo_eq all]
    split_ifs with h
    · have := ih F rep tail inv
      omega
    · have := ih (insert s(a,b) F) (mergeRep rep a b) tail (inv.merge ha hb h)
      have hc := inv.card
      omega

#print axioms sweepControl_le
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V]

/-- Control cost of one binaryTree call: building and walking the pair list
(2|ps|+|qs|+1 cells and frames), the sort, and the Kruskal sweep. -/
def treeSteps (xs : List V) (d : V → V → ℚ) (qs : List V) : ℕ :=
  let ps := qs.product qs
  let le := fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1
  let sorted := sortCount le ps.length ps
  (2*ps.length + qs.length + 1) + sortControl le ps.length ps + sweepControl xs sorted.1 ∅ id

theorem treeSteps_le {xs : List V} (all : ∀ x, x ∈ xs) (d : V → V → ℚ) (qs : List V) :
    treeSteps xs d qs ≤ 6*(binaryTree xs d qs).2 + 6 := by
  dsimp only [treeSteps,binaryTree]
  have sc := sortControl_le (fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1)
    (qs.product qs).length (qs.product qs)
  obtain ⟨eq,_⟩ := sortCount_spec
    (fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1)
    (qs.product qs).length (qs.product qs) le_rfl
  have sw := sweepControl_le all qs.toFinset
    (sortCount (fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1)
      (qs.product qs).length (qs.product qs)).1 ∅ id
    (fun q hq => by
      obtain ⟨x,y⟩ := q
      rw [eq,List.mem_mergeSort] at hq
      obtain ⟨h1,h2⟩ := List.mem_product.mp hq
      exact ⟨List.mem_toFinset.mpr h1,List.mem_toFinset.mpr h2⟩)
    (kruskalInv_init _)
  have lp : (qs.product qs).length = qs.length * qs.length := List.length_product qs qs
  rcases Nat.lt_or_ge (qs.product qs).length 2 with small | big
  · have : qs.length ≤ 1 := by nlinarith
    omega
  · have fl := sortCount_floor
      (fun a b : V × V => (Bits.Radial.leRat (d a.1 a.2) (d b.1 b.2)).1.1) (qs.product qs) big
    have : qs.length ≤ (qs.product qs).length := by rw [lp]; nlinarith
    omega

#print axioms treeSteps_le
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

theorem treeControl {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (qs : List (Fin n)) :
    let ps := qs.product qs
    sortControl (fun a b => (edgeProbe (meterMatrix xs read).1 a b).1) ps.length ps ≤
      3*(indexedTree xs read qs).1.2 + 1 := by
  dsimp only
  have e := (meterSort_spec (edgeProbe (meterMatrix xs read).1)
    ((room xs (readMatrix xs read).1 0 0 0)^4)
    (fun a b => (edgeProbe_spec all read 0 0 0 a b).2)
    (qs.product qs).length (qs.product qs)).1
  have c := sortControl_le (fun a b => (edgeProbe (meterMatrix xs read).1 a b).1)
    (qs.product qs).length (qs.product qs)
  have t : (meterSort (edgeProbe (meterMatrix xs read).1) (qs.product qs).length
      (qs.product qs)).1.2 ≤ (indexedTree xs read qs).1.2 := by
    simp only [indexedTree]
    omega
  rw [e] at t
  omega

#print axioms treeControl
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- The tree built in one radial layer has control cost within six times the
branch units, which the layer adds to its prepaid count g. -/
theorem branchSteps {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (S Q : Finset V)
    (next : Resume V) :
    (if 1 < Q.card then treeSteps xs d (enumerate xs Q) else 0) ≤
      6*(meterBranch xs d S Q next).1.2 + 6 := by
  dsimp only [meterBranch]
  split_ifs with h
  · obtain ⟨eq,_⟩ := meterTree_spec all d 0 0 0 (enumerate xs Q)
    simp only [eq]
    exact treeSteps_le all d (enumerate xs Q)
  · omega

#print axioms branchSteps
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem meterScan_count {α : Type*} (p : α → (Bool × ℕ) × ℕ) (js : List α) :
    (meterScan p js).1.1.2 ≤ js.length := by
  induction js with
  | nil => simp [meterScan]
  | cons j js ih =>
    simp only [meterScan,List.length_cons]
    split <;> dsimp only <;> omega

#print axioms meterScan_count
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Control steps of one score. Listing the tests walks xs with a membership walk of
T for each vertex. Each test lists U twice the same way and walks both ball lists
twice (map and sum). Building and splitting the 2|T| terms walks them six times;
Ratio.check already charges its own pass. -/
def scoreControl (xs : List V) (U T : Finset V) : ℕ :=
  (xs.length*(T.card+3)+1) + T.card*(2*(xs.length*(U.card+3) + 2*U.card + 3)) +
    (6*T.card+6)

/-- Control of the search: one frame and one score per scanned tick. -/
def searchControl (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q r : ℕ) : ℕ :=
  (meterSearch xs d U T L p q r).1.1.2 * (scoreControl xs U T + 2) + 1

theorem searchControl_le {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (U T : Finset V) (m k Z L p q r : ℕ) (hr : r ≤ m ∨ r ≤ 2*k) :
    searchControl xs d U T L p q r ≤ (room xs d m k Z)^4 := by
  obtain ⟨hn,hm,hk,-,-,-⟩ := room_bounds xs d m k Z
  have hU := Ratio.size_bound all U
  have hT := Ratio.size_bound all T
  have ev : (meterSearch xs d U T L p q r).1.1.2 ≤ r := by
    have := meterScan_count (meterScore xs d U T L p q) (ticks r)
    simpa [meterSearch,ticks] using this
  have sc : scoreControl xs U T ≤ 4*(xs.length+3)^3 := by
    have a : scoreControl xs U T ≤ (xs.length*(xs.length+3)+1) +
        xs.length*(2*(xs.length*(xs.length+3) + 2*xs.length + 3)) + (6*xs.length+6) := by
      unfold scoreControl
      gcongr
    refine a.trans ?_
    nlinarith [Nat.zero_le (xs.length^3),Nat.zero_le (xs.length^2)]
  have cube : 4*(xs.length+3)^3 + 2 ≤ (room xs d m k Z)^3 := by
    have b : 4*(xs.length+3)^3 + 2 ≤ (16*(xs.length+1))^3 := by
      have : (xs.length+3)^3 ≤ (3*(xs.length+1))^3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith [Nat.zero_le ((xs.length+1)^3)]
    exact b.trans (Nat.pow_le_pow_left hn 3)
  have hr1 : r + 1 ≤ room xs d m k Z := by omega
  unfold searchControl
  have s : (meterSearch xs d U T L p q r).1.1.2 * (scoreControl xs U T + 2) ≤
      r * (room xs d m k Z)^3 := Nat.mul_le_mul ev (by omega)
  have e : (room xs d m k Z)^4 = room xs d m k Z * (room xs d m k Z)^3 := by ring
  have pos : 1 ≤ (room xs d m k Z)^3 := Nat.one_le_pow _ _ (by omega)
  rw [e]
  nlinarith

#print axioms searchControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial
