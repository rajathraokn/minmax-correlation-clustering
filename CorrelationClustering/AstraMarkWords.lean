import CorrelationClustering.AstraWordControl

/-!
# Priced finite-set scans in `markTable`

Claude Code, 14 December 2026. `keyEntry` and `markTable` count
`∃ c ∈ p.2, …`, `U.filter …` and the flag test as `p.2.card`, `U.card` and
`p.2.card` abstract units. This module performs them as scans of the canonical
lists `enumerate xs S`. Each step is an early-exit or filtering scan with
`labelTest`, or with `keyTest` (a `labelTest` followed by a `vertexTest`).

* `anyScan`, `filterScan`: scans with a priced predicate, at most
  `length * P`.
* `enum_filter`: filtering a canonical list gives the canonical list of the
  filtered set, so building the class set needs no extra dedup or sort.
* `keyEntryP`, `markTableP`, `codeTableP`: the same values as `keyEntry`,
  `markTable` and `codeTable`. Each costs at most `2 * vertexFee n` times the
  abstract count.
* `markJobs`: `childJobs` with `codeTableP`. It returns the same codes and
  child charge as `runJobs`, and its local charge is at most
  `2 * vertexFee n` times that of `childJobs`.

Reads of the stored label function `p.1` are left unpriced here.
`memoRead_spec` and `labels_tape` price those reads.
-/

namespace CorrelationClustering.Astra.Exec.Bits.Words

section Scans
variable {V : Type*}

/-- Early-exit scan for an element satisfying `pred`. -/
def anyScan (pred : V → Bool × ℕ) : List V → Bool × ℕ
  | [] => (false,0)
  | v :: vs =>
    let t := pred v
    if t.1 then (true,t.2) else
    let r := anyScan pred vs
    (r.1,t.2+r.2)

theorem anyScan_spec (pred : V → Bool × ℕ) (P : ℕ) (l : List V) (h : ∀ v ∈ l, (pred v).2 ≤ P) :
    (anyScan pred l).1 = l.any (fun v => (pred v).1) ∧ (anyScan pred l).2 ≤ l.length * P := by
  induction l with
  | nil => simp [anyScan]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ih := ih (fun u hu => h u (by simp [hu]))
    rw [List.length_cons,Nat.succ_mul]
    cases e : (pred v).1
    · simp only [anyScan,e,Bool.false_eq_true,if_false,List.any_cons,Bool.false_or]
      exact ⟨ih.1,by have := ih.2; omega⟩
    · simp only [anyScan,e,if_true,List.any_cons,Bool.true_or]
      exact ⟨trivial,by omega⟩

/-- One filtering scan: the kept elements and the summed test charges. -/
def filterScan (pred : V → Bool × ℕ) (l : List V) : List V × ℕ :=
  (l.filter (fun v => (pred v).1),(l.map (fun v => (pred v).2)).sum)

theorem filterScan_cost (pred : V → Bool × ℕ) (P : ℕ) (l : List V)
    (h : ∀ v ∈ l, (pred v).2 ≤ P) : (filterScan pred l).2 ≤ l.length * P :=
  sum_le_length l _ P h

theorem enum_filter [DecidableEq V] (xs : List V) (S : Finset V) (f : V → Prop) [DecidablePred f] :
    enumerate xs (S.filter f) = (enumerate xs S).filter (fun v => decide (f v)) := by
  unfold enumerate
  rw [List.filter_filter]
  congr 1
  funext v
  simp [Finset.mem_filter,and_comm]

theorem any_enum [DecidableEq V] {xs : List V} (all : ∀ i, i ∈ xs) (S : Finset V) (f : V → Bool) :
    (enumerate xs S).any f = decide (∃ c ∈ S, f c = true) := by
  rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
  simp only [enumerate,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨c,⟨_,hc⟩,e⟩
    exact ⟨c,hc,e⟩
  · rintro ⟨c,hc,e⟩
    exact ⟨c,⟨all c,hc⟩,e⟩

end Scans

/-! ## Priced key comparisons -/

section Marks
variable {n : ℕ}

/-- Compare two keys `(label,vertex)`: one `labelTest`, then one `vertexTest`. -/
def keyTest (a c : Option (Fin n) × Fin n) : Bool × ℕ :=
  let s := labelTest a.1 c.1
  (s.1 && vertexTest a.2 c.2,s.2+vertexFee n)

theorem labelTest_true (a c : Option (Fin n)) : (labelTest a c).1 = true ↔ a = c :=
  (labelTest_spec a c).1

theorem keyTest_priced : Priced (keyTest (n := n)) (2*vertexFee n) := by
  intro a c
  obtain ⟨s,sc⟩ := labelTest_spec a.1 c.1
  refine ⟨?_,by unfold keyTest; dsimp only; omega⟩
  unfold keyTest
  simp only [Bool.and_eq_true,s,vertexTest_spec,Prod.ext_iff]

theorem labelScan_val {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (S : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (i : Option (Fin n)) :
    (anyScan (fun c => labelTest (g c) i) (enumerate xs S)).1 = decide (∃ c ∈ S, g c = i) := by
  rw [(anyScan_spec _ (vertexFee n) _ (fun c _ => (labelTest_spec (g c) i).2)).1,any_enum all]
  simp only [labelTest_true]

theorem labelFilter_val {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (S : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (i : Option (Fin n)) :
    (filterScan (fun c => labelTest (g c) i) (enumerate xs S)).1.toFinset =
      S.filter (fun c => g c = i) := by
  have e : (filterScan (fun c => labelTest (g c) i) (enumerate xs S)).1 =
      enumerate xs (S.filter (fun c => g c = i)) := by
    rw [enum_filter,filterScan]
    apply List.filter_congr
    intro c _
    dsimp only
    rw [Bool.eq_iff_iff,labelTest_true,decide_eq_true_eq]
  rw [e,enum_eq all]

def keyEntryP (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (get : Finset (Fin n) → Result (Fin n)) (v : Fin n) :=
  let i := p.1 v
  let ex := anyScan (fun c => labelTest (p.1 c) i) (enumerate xs p.2)
  if ex.1 then
    let F := filterScan (fun w => labelTest (p.1 w) i) (enumerate xs U)
    let out := get F.1.toFinset
    ((i,out.1 v),ex.2+F.2+out.2)
  else ((i,v),ex.2)

theorem keyEntryP_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (get : Finset (Fin n) → Result (Fin n)) (v : Fin n) :
    (keyEntryP xs U p get v).1 = (keyEntry U p get v).1 ∧
    (keyEntryP xs U p get v).2 ≤ vertexFee n * (keyEntry U p get v).2 := by
  have one : 1 ≤ vertexFee n := by unfold vertexFee; omega
  have ex := labelScan_val all p.2 p.1 (p.1 v)
  have exc := (anyScan_spec (fun c => labelTest (p.1 c) (p.1 v)) (vertexFee n) (enumerate xs p.2)
    (fun c _ => (labelTest_spec _ _).2)).2
  rw [enumerate_length all nd] at exc
  have fv := labelFilter_val all U p.1 (p.1 v)
  have fc := filterScan_cost (fun c => labelTest (p.1 c) (p.1 v)) (vertexFee n) (enumerate xs U)
    (fun c _ => (labelTest_spec _ _).2)
  rw [enumerate_length all nd] at fc
  unfold keyEntryP keyEntry
  dsimp only
  by_cases h : ∃ c ∈ p.2, p.1 c = p.1 v
  · have t : (anyScan (fun c => labelTest (p.1 c) (p.1 v)) (enumerate xs p.2)).1 = true := by
      rw [ex]; exact decide_eq_true h
    rw [if_pos t,if_pos h,fv]
    refine ⟨rfl,?_⟩
    dsimp only
    rw [Nat.mul_add,Nat.mul_add]
    have := Nat.le_mul_of_pos_left (get (U.filter fun w => p.1 w = p.1 v)).2 one
    nlinarith
  · have t : (anyScan (fun c => labelTest (p.1 c) (p.1 v)) (enumerate xs p.2)).1 = false := by
      rw [ex]; exact decide_eq_false h
    rw [if_neg (by rw [t]; exact Bool.false_ne_true),if_neg h]
    exact ⟨rfl,by dsimp only; nlinarith⟩

/-- Proof by the local model Goedel-Prover-V2-8B (Q4_K_M), attempt 2 in
`work/claude-pivot/attempts-marks/sum_mul_le-2.lean`. Three `<;> (try …)` tails
that did nothing were removed to satisfy the strict linter. Nothing else was
changed (`sum_mul_le-2-trimmed.lean`). -/
theorem map_sum_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c * g x) :
    (l.map f).sum ≤ c * (l.map g).sum := by
  have h₁ : (l.map f).sum ≤ c * (l.map g).sum := by
    induction l with
    | nil =>
      simp
    | cons a l ih =>
      simp_all [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_le_add]
  exact h₁

theorem tabulate_mul {V A B : Type*} [DecidableEq V] (xs : List V) (f : V → A × ℕ) (g : V → B × ℕ)
    (fa : V → A) (fb : V → B) (c : ℕ) (h : ∀ x, (f x).2 ≤ c * (g x).2) :
    (tabulate xs f fa).2 ≤ c * (tabulate xs g fb).2 := by
  simp only [tabulate,List.map_map,Function.comp_def]
  exact map_sum_le_mul xs _ _ c h

def markTableP (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (get : Finset (Fin n) → Result (Fin n)) :=
  let keys := tabulate xs (keyEntryP xs U p get) (fun v => (none,v))
  let flags := tabulate xs (fun v =>
    let e := anyScan (fun c => keyTest (keys.1 c) (keys.1 v)) (enumerate xs p.2)
    (if e.1 then some (keys.1 v) else none,e.2)) (fun _ => none)
  (flags.1,keys.2+flags.2)

theorem markTableP_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (get : Finset (Fin n) → Result (Fin n)) :
    (markTableP xs U p get).1 = (markTable xs U p get).1 ∧
    (markTableP xs U p get).2 ≤ 2*vertexFee n * (markTable xs U p get).2 := by
  have hk : (tabulate xs (keyEntryP xs U p get) (fun v => (none,v))).1 =
      (tabulate xs (keyEntry U p get) (fun v => (none,v))).1 :=
    tabulate_value xs _ _ _ (fun v => (keyEntryP_spec all nd U p get v).1)
  have kc := tabulate_mul xs (keyEntryP xs U p get) (keyEntry U p get) (fun v => (none,v))
    (fun v => (none,v)) (vertexFee n) (fun v => (keyEntryP_spec all nd U p get v).2)
  unfold markTableP markTable
  dsimp only
  rw [hk]
  set K := (tabulate xs (keyEntry U p get) (fun v => (none,v))).1 with hK
  have ok := keyTest_priced (n := n)
  have scan (v : Fin n) := anyScan_spec (fun c => keyTest (K c) (K v)) (2*vertexFee n)
    (enumerate xs p.2) (fun c _ => (ok _ _).2)
  have val (v : Fin n) :
      (anyScan (fun c => keyTest (K c) (K v)) (enumerate xs p.2)).1 =
        decide (∃ c ∈ p.2, K c = K v) := by
    rw [(scan v).1,any_enum all]
    simp only [(ok _ _).1]
  have fl : ∀ v, (anyScan (fun c => keyTest (K c) (K v)) (enumerate xs p.2)).2 ≤
      2*vertexFee n * p.2.card := by
    intro v
    have := (scan v).2
    rw [enumerate_length all nd] at this
    rw [Nat.mul_comm]
    exact this
  constructor
  · apply tabulate_value
    intro v
    dsimp only
    rw [val v]
    by_cases h : ∃ c ∈ p.2, K c = K v
    · simp [h]
    · simp [h]
  · have fc := tabulate_mul xs
      (fun v => (if (anyScan (fun c => keyTest (K c) (K v)) (enumerate xs p.2)).1 then
          some (K v) else none,(anyScan (fun c => keyTest (K c) (K v)) (enumerate xs p.2)).2))
      (fun v => (if ∃ c ∈ p.2, K c = K v then some (K v) else none,p.2.card))
      (fun _ => none) (fun _ => none) (2*vertexFee n) (fun v => fl v)
    have kc' : (tabulate xs (keyEntryP xs U p get) (fun v => (none,v))).2 ≤
        2*vertexFee n * (tabulate xs (keyEntry U p get) (fun v => (none,v))).2 :=
      kc.trans (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.mul_add]
    exact Nat.add_le_add kc' fc

def codeTableP (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (get : Finset (Fin n) → Result (Fin n)) :=
  let tab := ps.map (fun p => markTableP xs U p get)
  (memo xs (fun v => tab.map (fun t => t.1 v)) (fun _ => []),(tab.map Prod.snd).sum)

theorem codeTableP_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (get : Finset (Fin n) → Result (Fin n)) :
    (codeTableP xs U ps get).1 = (codeTable xs U ps get).1 ∧
    (codeTableP xs U ps get).2 ≤ 2*vertexFee n * (codeTable xs U ps get).2 := by
  constructor
  · simp only [codeTableP,codeTable,List.map_map,Function.comp_def,
      (markTableP_spec all nd U _ get).1]
  · simp only [codeTableP,codeTable,List.map_map,Function.comp_def]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (markTableP_spec all nd U p get).2 ih

/-- `childJobs` with the priced mark tables. -/
def markJobs (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (child : Finset (Fin n) → Result (Fin n)) :=
  let sets := keyDistinct (setTest xs) (jobs xs U ps)
  let tab := sets.1.map (fun P => (P,child P))
  let get := fun P =>
    let found := keyLookup (setTest xs) (id,0) P tab
    (found.1.1,found.2)
  let labels := codeTableP xs U ps get
  (labels.1,(tab.map (fun t => t.2.2)).sum,sets.2+labels.2)

theorem markJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (U : Finset (Fin n))
    (ps : List (Pass (Fin n))) (child : Finset (Fin n) → Result (Fin n)) :
    (markJobs xs U ps child).1 = (runJobs xs U ps child).1 ∧
    (markJobs xs U ps child).2.1 = (runJobs xs U ps child).2.1 ∧
    (markJobs xs U ps child).2.2 ≤ 2*vertexFee n * (childJobs xs U ps child).2.2 := by
  have one : 1 ≤ vertexFee n := by unfold vertexFee; omega
  obtain ⟨e1,e2⟩ := childJobs_eq all U ps child
  let tab := (keyDistinct (setTest xs) (jobs xs U ps)).1.map (fun P => (P,child P))
  let get := fun P =>
    let found := keyLookup (setTest xs) (id,0) P tab
    (found.1.1,found.2)
  obtain ⟨v,c⟩ := codeTableP_spec all nd U ps get
  refine ⟨?_,e2,?_⟩
  · rw [← e1]
    exact v
  · simp only [markJobs,childJobs]
    rw [Nat.mul_add]
    have := Nat.le_mul_of_pos_left (keyDistinct (setTest xs) (jobs xs U ps)).2
      (show 0 < 2*vertexFee n by omega)
    exact Nat.add_le_add this c

/-- With all comparisons priced, the local charge of `runJobs` on its passes. -/
theorem markJobs_cost {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (d : Fin n → Fin n → ℚ) (R t : ℚ) (k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let ps := Exec.passes xs d U R t k M
    (markJobs xs U ps child).2.2 ≤ 2*vertexFee n *
      (xs.length^2 * setPrice xs +
        k * (xs.length*(xs.length+xs.length+xs.length*setPrice xs) + xs.length*xs.length)) := by
  intro ps
  exact (markJobs_spec all nd U ps child).2.2.trans
    (Nat.mul_le_mul_left _ (childJobs_cost all nd U d R t k M child))

end Marks

#print axioms anyScan_spec
#print axioms enum_filter
#print axioms keyTest_priced
#print axioms keyEntryP_spec
#print axioms markTableP_spec
#print axioms codeTableP_spec
#print axioms markJobs_spec
#print axioms markJobs_cost
end CorrelationClustering.Astra.Exec.Bits.Words
