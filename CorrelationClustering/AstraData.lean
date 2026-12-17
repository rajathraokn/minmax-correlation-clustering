import CorrelationClustering.AstraProbe
import CorrelationClustering.AstraAssemble

namespace CorrelationClustering.Astra.Exec
variable {V A I : Type*} [DecidableEq V] {vs : List V}

/-- An association-list query, charging the prefix that is actually read. -/
def lookupCount [DecidableEq I] (fallback : A) (key : I) : List (I × A) → A × ℕ
  | [] => (fallback,0)
  | (x,a) :: tail =>
    if x = key then (a,1) else
      let out := lookupCount fallback key tail
      (out.1,1+out.2)

theorem lookupCount_spec [DecidableEq I] (fallback : A) (key : I) (tab : List (I × A)) :
    (lookupCount fallback key tab).1 = fetch fallback key tab ∧
    (lookupCount fallback key tab).2 ≤ tab.length := by
  induction tab with
  | nil => simp [lookupCount,fetch]
  | cons p tail ih =>
    obtain ⟨x,a⟩ := p
    rw [lookupCount,fetch,List.length_cons]
    split <;> simp [ih.1]; omega

/-- Keep the last occurrence, just as List.dedup does. -/
def distinctCount [DecidableEq I] : List I → List I × ℕ
  | [] => ([],0)
  | x :: xs =>
    let tail := distinctCount xs
    (if x ∈ tail.1 then tail.1 else x :: tail.1,tail.2+tail.1.length)

theorem distinct_spec [DecidableEq I] (xs : List I) :
    (distinctCount xs).1 = xs.dedup ∧ (distinctCount xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [distinctCount]
  | cons x xs ih =>
    rw [distinctCount,List.length_cons]
    simp only [ih.1]
    constructor
    · split
      · exact (List.dedup_cons_of_mem' (by assumption)).symm
      · exact (List.dedup_cons_of_notMem' (by assumption)).symm
    · nlinarith [ih.2,(List.dedup_sublist xs).length_le]

/-- Count distance tests at the roots and equality tests for insertion.
Both scans are charged at the current number of roots. -/
def packCount (near : V → V → Bool) : List V → Finset V × ℕ
  | [] => (∅,0)
  | x :: xs =>
    let tail := packCount near xs
    let Q := tail.1
    (if ∃ q ∈ Q, near x q = true then Q else insert x Q, tail.2 + 2*Q.card)

theorem packCount_spec (near : V → V → Bool) (xs : List V) :
    (packCount near xs).1 = roots near xs ∧
    (packCount near xs).1.card ≤ xs.length ∧ (packCount near xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [packCount,roots]
  | cons x xs ih =>
    rw [packCount,roots,List.length_cons]
    refine ⟨by simp only [ih.1],?_,?_⟩
    · split
      · exact ih.2.1.trans (Nat.le_succ _)
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih.2.1)
    · dsimp only
      nlinarith [ih.2.1,ih.2.2]

/-- Store the result of one counted computation per vertex. -/
def tabulate (xs : List V) (f : V → A × ℕ) (fallback : V → A) :=
  let tab := xs.map fun x => (x,f x)
  (fun x => (fetch (fallback x,0) x tab).1,(tab.map fun x => x.2.2).sum)

theorem tabulate_spec (all : ∀ x, x ∈ vs) (f : V → A × ℕ) (fallback : V → A)
    (g : V → A) (C : ℕ) (spec : ∀ x, (f x).1 = g x ∧ (f x).2 ≤ C) :
    (tabulate vs f fallback).1 = g ∧ (tabulate vs f fallback).2 ≤ vs.length*C := by
  constructor
  · funext x
    exact (congrArg Prod.fst (fetch_map (fallback x,0) f vs x (all x))).trans (spec x).1
  · clear all
    induction vs with
    | nil => simp [tabulate]
    | cons x xs ih =>
      simp only [tabulate,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
      rw [add_comm _ C]
      exact Nat.add_le_add (spec x).2 ih

/-- Evaluate each key once for the association list and once as a query. -/
def labelTable [DecidableEq I] (xs : List V) (key : V → I) :=
  let entries := xs.map (fun x => (x,key x))
  tabulate xs (fun x =>
    let k := key x
    let out := probe (fun p : V × I => decide (p.2 = k)) entries
    ((out.1.map Prod.fst).getD x,out.2)) id

theorem labelTable_spec [DecidableEq I] (all : ∀ x, x ∈ vs) (key : V → I) :
    (labelTable vs key).1 = rep vs key ∧ (labelTable vs key).2 ≤ vs.length^2 := by
  rw [sq]
  apply tabulate_spec all
  intro x
  let p := fun q : V × I => decide (q.2 = key x)
  let f := fun y => (y,key y)
  obtain ⟨eq,le⟩ := probe_spec p (vs.map f)
  refine ⟨?_,le.trans (by simp)⟩
  change (((probe p (vs.map f)).1.map Prod.fst).getD x) = _
  rw [eq,List.find?_map]
  simp [rep,p,f,Function.comp_def]

/-- Precompute the touched residual classes once, before relabelling. -/
def joinTable (xs : List V) (d : V → V → ℚ) (S U : Finset V) (μ : ℚ)
    (p : V → Option V) (f : V → V) :=
  let hit := (U.filter (fun a => ∃ b ∈ S, b ∉ U ∧ d b a < μ/4)).image f
  let out := labelTable xs (attach U p f (· ∈ hit))
  (out.1,out.2 + U.card*S.card)

theorem card_cap (all : ∀ x, x ∈ vs) (S : Finset V) : S.card ≤ vs.length :=
  (Finset.card_le_card (show S ⊆ vs.toFinset from fun x _ =>
    List.mem_toFinset.mpr (all x))).trans (List.toFinset_card_le _)

theorem joinTable_spec (all : ∀ x, x ∈ vs) (d : V → V → ℚ) (S U : Finset V) (μ : ℚ)
    (p : V → Option V) (f : V → V) :
    (joinTable vs d S U μ p f).1 = joinParts vs d S U μ p f ∧
    (joinTable vs d S U μ p f).2 ≤ vs.length^2 + vs.length^2 := by
  let hit := (U.filter (fun a => ∃ b ∈ S, b ∉ U ∧ d b a < μ/4)).image f
  have eq : attach U p f (· ∈ hit) =
      attach U p f (fun l => ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ d b a < μ/4) := by
    funext x
    have iff : f x ∈ hit ↔ ∃ a ∈ U, f a = f x ∧ ∃ b ∈ S, b ∉ U ∧ d b a < μ/4 := by
      simp only [hit,Finset.mem_image,Finset.mem_filter]
      exact exists_congr fun _ => by tauto
    simp only [attach,iff]
  obtain ⟨e,le⟩ := labelTable_spec all (attach U p f (· ∈ hit))
  exact ⟨e.trans (congrArg (rep vs) eq),Nat.add_le_add le
    ((Nat.mul_le_mul (card_cap all U) (card_cap all S)).trans_eq (sq _).symm)⟩

#print axioms lookupCount_spec
#print axioms distinct_spec
#print axioms packCount_spec
#print axioms labelTable_spec
#print axioms joinTable_spec
end CorrelationClustering.Astra.Exec
