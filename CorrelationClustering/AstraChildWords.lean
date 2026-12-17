import CorrelationClustering.AstraRepWords
import CorrelationClustering.AstraJobs

/-!
# Child tables: priced key comparisons in `runJobs`

Claude Code, 14 December 2026, for the child-tables piece of queue item 2.

`runJobs` deduplicates the requested child sets (`distinctCount`), stores the
child results in an association list keyed by vertex sets, and reads it with
`lookupCount`. Those routines count one unit per examined cell, but a cell is a
comparison of two keys.

* `keyMem`, `keyDistinct`, `keyLookup` work for any key type with a priced
  equality test. Their charge is at most the abstract count of
  `distinctCount` or `lookupCount` times the price of one test.
* `setTest` compares two vertex sets through their canonical lists
  `enumerate xs P`, with one `vertexTest` per position. Its price is
  `(xs.length+1) * vertexFee n`.
* `childJobs` is `runJobs` with every dedup and child-table comparison done by
  `setTest`. `childJobs_eq` gives the same codes and child charge as `runJobs`,
  and `childJobs_cost` bounds the local charge.

The membership tests and label comparisons that `markTable` counts as
`p.2.card + U.card` units keep their abstract count here.
-/

namespace CorrelationClustering.Astra.Exec.Bits.Words

/-! ## Generic priced keys -/

section Keys
variable {I A : Type*}

/-- An equality test with result `a = c` and charge at most `P`. -/
def Priced (eqT : I → I → Bool × ℕ) (P : ℕ) : Prop :=
  ∀ a c, ((eqT a c).1 = true ↔ a = c) ∧ (eqT a c).2 ≤ P

def keyMem (eqT : I → I → Bool × ℕ) (x : I) : List I → Bool × ℕ
  | [] => (false,0)
  | y :: ys =>
    let t := eqT y x
    if t.1 then (true,t.2) else
    let r := keyMem eqT x ys
    (r.1,t.2+r.2)

theorem keyMem_spec {eqT : I → I → Bool × ℕ} {P : ℕ} (ok : Priced eqT P) (x : I) (l : List I) :
    ((keyMem eqT x l).1 = true ↔ x ∈ l) ∧ (keyMem eqT x l).2 ≤ l.length * P := by
  induction l with
  | nil => simp [keyMem]
  | cons y ys ih =>
    rw [List.length_cons,Nat.succ_mul]
    by_cases h : y = x
    · have e : (eqT y x).1 = true := (ok y x).1.mpr h
      simp only [keyMem,e,if_true,List.mem_cons]
      exact ⟨by simp [h],(ok y x).2.trans (Nat.le_add_left _ _)⟩
    · have e : (eqT y x).1 = false := by
        cases c : (eqT y x).1
        · rfl
        · exact absurd ((ok y x).1.mp c) h
      simp only [keyMem,e,Bool.false_eq_true,if_false,List.mem_cons]
      refine ⟨by rw [ih.1]; exact ⟨Or.inr,fun o => o.resolve_left (fun q => h q.symm)⟩,?_⟩
      have := (ok y x).2
      have := ih.2
      omega

def keyDistinct (eqT : I → I → Bool × ℕ) : List I → List I × ℕ
  | [] => ([],0)
  | x :: xs =>
    let tail := keyDistinct eqT xs
    let m := keyMem eqT x tail.1
    (if m.1 then tail.1 else x :: tail.1,tail.2+m.2)

theorem keyDistinct_spec [DecidableEq I] {eqT : I → I → Bool × ℕ} {P : ℕ} (ok : Priced eqT P)
    (xs : List I) :
    (keyDistinct eqT xs).1 = (distinctCount xs).1 ∧
    (keyDistinct eqT xs).2 ≤ (distinctCount xs).2 * P := by
  induction xs with
  | nil => simp [keyDistinct,distinctCount]
  | cons x xs ih =>
    obtain ⟨e,c⟩ := ih
    have m := keyMem_spec ok x (keyDistinct eqT xs).1
    rw [e] at m
    simp only [keyDistinct,distinctCount]
    rw [e]
    constructor
    · by_cases h : x ∈ (distinctCount xs).1
      · simp [h,m.1.mpr h]
      · have f : (keyMem eqT x (distinctCount xs).1).1 = false := by
          cases q : (keyMem eqT x (distinctCount xs).1).1
          · rfl
          · exact absurd (m.1.mp q) h
        simp [h,f]
    · rw [Nat.add_mul]
      exact Nat.add_le_add c m.2

def keyLookup (eqT : I → I → Bool × ℕ) (fallback : A) (key : I) : List (I × A) → A × ℕ
  | [] => (fallback,0)
  | (x,a) :: tail =>
    let t := eqT x key
    if t.1 then (a,t.2) else
    let out := keyLookup eqT fallback key tail
    (out.1,t.2+out.2)

theorem keyLookup_spec [DecidableEq I] {eqT : I → I → Bool × ℕ} {P : ℕ} (ok : Priced eqT P)
    (fallback : A) (key : I) (tab : List (I × A)) :
    (keyLookup eqT fallback key tab).1 = (lookupCount fallback key tab).1 ∧
    (keyLookup eqT fallback key tab).2 ≤ (lookupCount fallback key tab).2 * P := by
  induction tab with
  | nil => simp [keyLookup,lookupCount]
  | cons p tail ih =>
    obtain ⟨x,a⟩ := p
    by_cases h : x = key
    · subst h
      have e : (eqT x x).1 = true := (ok x x).1.mpr rfl
      simp only [keyLookup,lookupCount,e,if_true,if_pos rfl,one_mul]
      exact ⟨trivial,(ok x x).2⟩
    · have e : (eqT x key).1 = false := by
        cases c : (eqT x key).1
        · rfl
        · exact absurd ((ok x key).1.mp c) h
      simp only [keyLookup,lookupCount,e,h,Bool.false_eq_true,if_false]
      refine ⟨ih.1,?_⟩
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (ok x key).2 ih.2

end Keys

/-! ## Vertex sets as canonical lists -/

section Sets
variable {n : ℕ}

def listTest : List (Fin n) → List (Fin n) → Bool × ℕ
  | [], [] => (true,1)
  | x :: xs, y :: ys =>
    if vertexTest x y then
      let r := listTest xs ys
      (r.1,vertexFee n+r.2)
    else (false,vertexFee n)
  | _, _ => (false,1)

theorem listTest_spec (l l' : List (Fin n)) :
    ((listTest l l').1 = true ↔ l = l') ∧ (listTest l l').2 ≤ (l.length+1) * vertexFee n := by
  have one : 1 ≤ vertexFee n := by unfold vertexFee; omega
  induction l generalizing l' with
  | nil => cases l' <;> simp [listTest,one]
  | cons x xs ih =>
    cases l' with
    | nil => simp [listTest]; nlinarith
    | cons y ys =>
      by_cases h : x = y
      · subst h
        have e : vertexTest x x = true := (vertexTest_spec x x).mpr rfl
        simp only [listTest,e,if_true,List.cons.injEq,true_and,List.length_cons]
        exact ⟨(ih ys).1,by have := (ih ys).2; rw [Nat.succ_mul]; omega⟩
      · have e : vertexTest x y = false := by
          cases c : vertexTest x y
          · rfl
          · exact absurd ((vertexTest_spec x y).mp c) h
        simp only [listTest,e,Bool.false_eq_true,if_false,List.cons.injEq,h,false_and,
          List.length_cons,iff_false,not_false_eq_true,true_and]
        nlinarith

/-- Compare two vertex sets through their lists in the order of `xs`. -/
def setTest (xs : List (Fin n)) (P Q : Finset (Fin n)) : Bool × ℕ :=
  listTest (enumerate xs P) (enumerate xs Q)

def setPrice (xs : List (Fin n)) := (xs.length+1) * vertexFee n

theorem setTest_priced {xs : List (Fin n)} (all : ∀ i, i ∈ xs) :
    Priced (setTest xs) (setPrice xs) := by
  intro P Q
  obtain ⟨e,c⟩ := listTest_spec (enumerate xs P) (enumerate xs Q)
  refine ⟨?_,c.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (List.length_filter_le _ _)))⟩
  rw [setTest,e]
  constructor
  · intro h
    rw [← enum_eq all P,← enum_eq all Q,h]
  · rintro rfl
    rfl

end Sets

/-! ## `runJobs` with priced child tables -/

section Child
variable {V A : Type*} [DecidableEq V] {vs : List V}

theorem fetch_fst {I B : Type*} [DecidableEq I] (fb : B) (key : I) (l : List I)
    (f g : I → B × ℕ) (h : ∀ x, (f x).1 = (g x).1) :
    (Exec.fetch (fb,0) key (l.map fun x => (x,f x))).1 =
      (Exec.fetch (fb,0) key (l.map fun x => (x,g x))).1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,Exec.fetch]
    split
    · exact h x
    · exact ih

theorem tabulate_value (xs : List V) (f g : V → A × ℕ) (fb : V → A)
    (h : ∀ x, (f x).1 = (g x).1) : (tabulate xs f fb).1 = (tabulate xs g fb).1 := by
  funext x
  exact fetch_fst (fb x) x xs f g h

theorem markTable_value (xs : List V) (U : Finset V) (p : Pass V)
    (get get' : Finset V → Result V) (h : ∀ P, (get P).1 = (get' P).1) :
    (markTable xs U p get).1 = (markTable xs U p get').1 := by
  have hk : (tabulate xs (keyEntry U p get) (fun v => (none,v))).1 =
      (tabulate xs (keyEntry U p get') (fun v => (none,v))).1 := by
    apply tabulate_value
    intro v
    unfold keyEntry
    dsimp only
    split <;> simp [h]
  simp only [markTable,hk]

theorem codeTable_value (xs : List V) (U : Finset V) (ps : List (Pass V))
    (get get' : Finset V → Result V) (h : ∀ P, (get P).1 = (get' P).1) :
    (codeTable xs U ps get).1 = (codeTable xs U ps get').1 := by
  simp only [codeTable,List.map_map,Function.comp_def,markTable_value xs U _ get get' h]

/-- `markTable_spec` with a general bound `G` on one lookup. -/
theorem markTable_cost (all : ∀ x, x ∈ vs) (U : Finset V) (p : Pass V)
    (get : Finset V → Result V) (G : ℕ) (cost : ∀ P, (get P).2 ≤ G) :
    (markTable vs U p get).2 ≤ vs.length*(vs.length+vs.length+G) + vs.length*vs.length := by
  have short := card_cap all p.2
  have b := (tabulate_spec all (keyEntry U p get) (fun v => (none,v))
    (fun v => (keyEntry U p get v).1) (vs.length+vs.length+G) (by
      intro v
      refine ⟨rfl,?_⟩
      unfold keyEntry
      dsimp only
      split
      · exact Nat.add_le_add (Nat.add_le_add short (card_cap all U)) (cost _)
      · omega)).2
  let keys := tabulate vs (keyEntry U p get) (fun v => (none,v))
  let fl := fun v => (if ∃ c ∈ p.2, keys.1 c = keys.1 v then some (keys.1 v) else none,p.2.card)
  have c := (tabulate_spec all fl (fun _ => none) (fun v => (fl v).1) p.2.card
    (fun v => ⟨rfl,le_rfl⟩)).2
  simp only [markTable]
  exact Nat.add_le_add b (c.trans (Nat.mul_le_mul_left _ short))

theorem codeTable_cost (all : ∀ x, x ∈ vs) (U : Finset V) (ps : List (Pass V))
    (get : Finset V → Result V) (G : ℕ) (cost : ∀ P, (get P).2 ≤ G) :
    (codeTable vs U ps get).2 ≤
      ps.length * (vs.length*(vs.length+vs.length+G) + vs.length*vs.length) := by
  induction ps with
  | nil => simp [codeTable]
  | cons p tail ih =>
    simp only [codeTable,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [add_comm _ (_ + _)]
    exact Nat.add_le_add (markTable_cost all U p get G cost) ih

end Child

section ChildJobs
variable {n : ℕ}

/-- `runJobs` with the dedup and the child-table lookups done by `setTest`. -/
def childJobs (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (child : Finset (Fin n) → Result (Fin n)) :=
  let sets := keyDistinct (setTest xs) (jobs xs U ps)
  let tab := sets.1.map (fun P => (P,child P))
  let get := fun P =>
    let found := keyLookup (setTest xs) (id,0) P tab
    (found.1.1,found.2)
  let labels := codeTable xs U ps get
  (labels.1,(tab.map (fun t => t.2.2)).sum,sets.2+labels.2)

theorem childJobs_eq {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (U : Finset (Fin n))
    (ps : List (Pass (Fin n))) (child : Finset (Fin n) → Result (Fin n)) :
    (childJobs xs U ps child).1 = (runJobs xs U ps child).1 ∧
    (childJobs xs U ps child).2.1 = (runJobs xs U ps child).2.1 := by
  have ok := setTest_priced all
  have sets := (keyDistinct_spec ok (jobs xs U ps)).1
  let tab := (distinctCount (jobs xs U ps)).1.map (fun P => (P,child P))
  have look (P : Finset (Fin n)) :
      (keyLookup (setTest xs) (id,0) P tab).1.1 = (lookupCount (id,0) P tab).1.1 :=
    congrArg Prod.fst (keyLookup_spec ok (id,0) P tab).1
  simp only [childJobs,runJobs,sets]
  exact ⟨codeTable_value xs U ps _ _ look,trivial⟩

/-- The local charge of `childJobs` on the passes of `runJobs_spec`. -/
theorem childJobs_cost {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (d : Fin n → Fin n → ℚ) (R t : ℚ) (k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let ps := Exec.passes xs d U R t k M
    (childJobs xs U ps child).2.2 ≤
      xs.length^2 * setPrice xs +
        k * (xs.length*(xs.length+xs.length+xs.length*setPrice xs) + xs.length*xs.length) := by
  intro ps
  have ok := setTest_priced all
  have plen : ps.length = k := by
    suffices ∀ j T, (Grid.cover d (enumerate xs U) (2*k) R t j T).length = j from this k _
    intro j
    induction j with
    | zero => simp [Grid.cover]
    | succ j ih => intro T; rw [Grid.cover,List.length_cons,ih]
  have joblen : (jobs xs U ps).length ≤ xs.length :=
    (jobs_le all nd U d _ _ _ _ _ _).trans (card_cap all _)
  obtain ⟨se,sc⟩ := keyDistinct_spec ok (jobs xs U ps)
  obtain ⟨uniq,dc⟩ := distinct_spec (jobs xs U ps)
  have le : (keyDistinct (setTest xs) (jobs xs U ps)).1.length ≤ xs.length := by
    rw [se,uniq]
    exact requests_bound all nd U d R t k M
  let tab := (keyDistinct (setTest xs) (jobs xs U ps)).1.map (fun P => (P,child P))
  let get := fun P =>
    let found := keyLookup (setTest xs) (id,0) P tab
    (found.1.1,found.2)
  have bound (P : Finset (Fin n)) : (get P).2 ≤ xs.length * setPrice xs := by
    have a := (keyLookup_spec ok (id,0) P tab).2
    have b := (lookupCount_spec (id,0) P tab).2
    have hl : tab.length ≤ xs.length := by simpa only [tab,List.length_map] using le
    exact a.trans (Nat.mul_le_mul_right _ (b.trans hl))
  have code := codeTable_cost all U ps get (xs.length * setPrice xs) bound
  rw [plen] at code
  have dedup : (keyDistinct (setTest xs) (jobs xs U ps)).2 ≤ xs.length^2 * setPrice xs :=
    sc.trans (Nat.mul_le_mul_right _ (dc.trans (Nat.pow_le_pow_left joblen 2)))
  exact Nat.add_le_add dedup code

end ChildJobs

#print axioms keyDistinct_spec
#print axioms keyLookup_spec
#print axioms setTest_priced
#print axioms codeTable_value
#print axioms codeTable_cost
#print axioms childJobs_eq
#print axioms childJobs_cost
end CorrelationClustering.Astra.Exec.Bits.Words
