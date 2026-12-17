import CorrelationClustering.AstraData

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Per vertex, certify an active part, construct its key set, then
retrieve its result. Only the matching prefix of the cache is read. -/
def keyEntry (U : Finset V) (p : Pass V) (get : Finset V → Result V) (v : V) :=
  let i := p.1 v
  if ∃ c ∈ p.2, p.1 c = i then
    let out := get (U.filter (fun w => p.1 w = i))
    ((i,out.1 v),p.2.card + U.card + out.2)
  else ((i,v),p.2.card)

def markTable (xs : List V) (U : Finset V) (p : Pass V) (get : Finset V → Result V) :=
  let keys := tabulate xs (keyEntry U p get) (fun v => (none,v))
  let flags := tabulate xs (fun v =>
    (if ∃ c ∈ p.2, keys.1 c = keys.1 v then some (keys.1 v) else none,p.2.card))
    (fun _ => none)
  (flags.1,keys.2+flags.2)

def markCap (n : ℕ) := n*(n+n+n)+n*n

theorem markTable_spec (all : ∀ x, x ∈ vs) (U : Finset V) (p : Pass V)
    (get : Finset V → Result V) (cost : ∀ P, (get P).2 ≤ vs.length) :
    (markTable vs U p get).1 = mark U (fun P => (get P).1) p ∧
    (markTable vs U p get).2 ≤ markCap vs.length := by
  let f := fun i => if ∃ c ∈ p.2, p.1 c = i then
    (get (U.filter (fun w => p.1 w = i))).1 else id
  let key := fun v => (p.1 v,f (p.1 v) v)
  have short := card_cap all p.2
  obtain ⟨eq,b⟩ := tabulate_spec all (keyEntry U p get) (fun v => (none,v)) key
    (vs.length+vs.length+vs.length) (by
      intro v
      dsimp only [keyEntry,key,f]
      split
      · exact ⟨rfl,Nat.add_le_add (Nat.add_le_add short (card_cap all U)) (cost _)⟩
      · exact ⟨rfl,by omega⟩)
  simp only [markTable,eq]
  obtain ⟨out,h⟩ := tabulate_spec all (fun v =>
    (if ∃ c ∈ p.2, key c = key v then some (key v) else none,p.2.card))
    (fun _ => none) (retain p.2 p.1 f) vs.length (fun _ => ⟨rfl,short⟩)
  exact ⟨out,Nat.add_le_add b h⟩

def codeTable (xs : List V) (U : Finset V) (ps : List (Pass V))
    (get : Finset V → Result V) :=
  let tab := ps.map (fun p => markTable xs U p get)
  (memo xs (fun v => tab.map (fun t => t.1 v)) (fun _ => []),(tab.map Prod.snd).sum)

theorem codeTable_spec (all : ∀ x, x ∈ vs) (U : Finset V) (ps : List (Pass V))
    (get : Finset V → Result V) (cost : ∀ P, (get P).2 ≤ vs.length) :
    (codeTable vs U ps get).1 = codes U (fun P => (get P).1) ps ∧
    (codeTable vs U ps get).2 ≤ ps.length * markCap vs.length := by
  have h (p) := markTable_spec all U p get cost
  constructor
  · simp only [codeTable,memo_eq all,List.map_map,Function.comp_def,fun p => (h p).1]
    rfl
  induction ps with
  | nil => simp [codeTable]
  | cons p tail ih =>
    simp only [codeTable,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [add_comm _ (markCap _)]
    exact Nat.add_le_add (h p).2 ih

/-- The second field is the sum of child charges. The third is local
work for deduplication and marking. -/
def runJobs (xs : List V) (U : Finset V) (ps : List (Pass V)) (child : Finset V → Result V) :=
  let sets := distinctCount (jobs xs U ps)
  let tab := sets.1.map (fun P => (P,child P))
  let get := fun P =>
    let found := lookupCount (id,0) P tab
    (found.1.1,found.2)
  let labels := codeTable xs U ps get
  (labels.1,(tab.map (fun t => t.2.2)).sum,sets.2+labels.2)

def jobsCap (n k : ℕ) := n^2 + k*markCap n

theorem runJobs_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (U : Finset V)
    (d : V → V → ℚ) (R t : ℚ) (k M C : ℕ)
    (child : Finset V → Result V) (f : Finset V → V → V)
    (hl : ∀ P, (child P).1 = f P ∧ (child P).2 ≤ C) :
    let ps := passes vs d U R t k M
    let out := runJobs vs U ps child
    out.1 = codes U f ps ∧ out.2.1 ≤ vs.length*C ∧ out.2.2 ≤ jobsCap vs.length k := by
  intro ps out
  have plen : ps.length = k := by
    suffices ∀ j T, (Grid.cover d (enumerate vs U) (2*k) R t j T).length = j from this k _
    intro j
    induction j with
    | zero => simp [Grid.cover]
    | succ j ih => intro T; rw [Grid.cover,List.length_cons,ih]
  have joblen : (jobs vs U ps).length ≤ vs.length :=
    (jobs_le all nd U d _ _ _ _ _ _).trans (card_cap all _)
  let sets := requests vs U ps
  have le : sets.length ≤ vs.length := requests_bound all nd U d R t k M
  let tab := sets.map (fun P => (P,child P))
  let get := fun P => ((lookupCount (id,0) P tab).1.1,(lookupCount (id,0) P tab).2)
  have bound (P) : (get P).2 ≤ vs.length :=
    (lookupCount_spec (id,0) P tab).2.trans (by simpa only [tab,List.length_map] using le)
  obtain ⟨eq,charge⟩ := codeTable_spec all U ps get bound
  obtain ⟨hit,total⟩ := batch_spec sets child f C hl
  have agree : codes U (fun P => (get P).1) ps = codes U f ps := by
    apply codes_ext all
    intro P hp
    exact (congrArg Prod.fst (lookupCount_spec (id,0) P tab).1).trans (hit P hp)
  obtain ⟨uniq,dc⟩ := distinct_spec (jobs vs U ps)
  change (distinctCount (jobs vs U ps)).1 = sets at uniq
  rw [plen] at charge
  dsimp only [out,runJobs]
  rw [uniq]
  exact ⟨eq.trans agree,total.trans (Nat.mul_le_mul_right _ le),
    Nat.add_le_add (dc.trans (Nat.pow_le_pow_left joblen 2)) charge⟩

#print axioms markTable_spec
#print axioms runJobs_spec
end CorrelationClustering.Astra.Exec
