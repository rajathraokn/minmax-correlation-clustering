import CorrelationClustering.AstraIndexedFilters
import CorrelationClustering.AstraHistoryBoot

/-!
# Label tables: charged lookups and word storage on the flat binary log

Claude Code, 14 December 2026, for the labels piece of queue item 2.

* `vertexFetch`, `memoRead`, `labelRead`: lookups in vertex-keyed association
  lists, each key test charged `vertexFee n` through `vertexTest`.
* `labelTest`, `classScan`, `meterJobs`: the label comparisons that build the
  child sets of `jobs`, with every read and comparison charged.
* `compile`: a program over `N` words of width `b` becomes a
  `History.Controller` that issues exactly `b` bit requests per word request.
  `compile_run` matches the ideal word table and `compile_simulate` transfers
  the `simulate_spec` charge.
* `labels_tape`, `firstLabels_tape`, `labels_tape_le`: the first-centre label
  table stored and read back through `simulate`.

The work inside a controller (choosing the next request) is not charged here,
as in `History.simulate_spec`.
-/

namespace CorrelationClustering.Astra.Exec.Bits.Words
open History

section Lookups

variable {n : ℕ} {A : Type*}

/-! ## Charged lookups in vertex-keyed tables -/

/-- `Exec.fetch` with every key test done by the binary vertex comparison. -/
def vertexFetch (fallback : A) (key : Fin n) : List (Fin n × A) → A × ℕ
  | [] => (fallback,0)
  | (x,a)::tail =>
    if vertexTest x key then (a,vertexFee n) else
    let z := vertexFetch fallback key tail
    (z.1,vertexFee n+z.2)

theorem vertexFetch_spec (fallback : A) (key : Fin n) (tab : List (Fin n × A)) :
    (vertexFetch fallback key tab).1 = Exec.fetch fallback key tab ∧
    (vertexFetch fallback key tab).2 ≤ tab.length * vertexFee n := by
  induction tab with
  | nil => simp [vertexFetch,Exec.fetch]
  | cons p tail ih =>
    obtain ⟨x,a⟩ := p
    rw [List.length_cons,Nat.succ_mul]
    by_cases h : x = key
    · subst h
      have e : vertexTest x x = true := (vertexTest_spec x x).mpr rfl
      simp only [vertexFetch,Exec.fetch,e,if_true]
      exact ⟨trivial,Nat.le_add_left _ _⟩
    · have e : vertexTest x key = false := by
        cases c : vertexTest x key
        · rfl
        · exact absurd ((vertexTest_spec x key).mp c) h
      simp only [vertexFetch,Exec.fetch,e,h,if_false,Bool.false_eq_true]
      exact ⟨ih.1,by omega⟩

/-- Read one entry of a table built by `memo`. -/
def memoRead (xs : List (Fin n)) (f fallback : Fin n → A) (x : Fin n) :=
  vertexFetch (fallback x) x (xs.map (fun y => (y,f y)))

theorem memoRead_spec (xs : List (Fin n)) (f fallback : Fin n → A) (x : Fin n) :
    (memoRead xs f fallback x).1 = memo xs f fallback x ∧
    (memoRead xs f fallback x).2 ≤ xs.length * vertexFee n := by
  have h := vertexFetch_spec (fallback x) x (xs.map (fun y => (y,f y)))
  rw [List.length_map] at h
  exact h

/-- Read the stored first-centre label of `x` from the table that
`indexedLabels` returns. -/
def labelRead (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) (x : Fin n) :=
  memoRead xs (fun y => (Radial.meterFirst (Radial.probeAt get j L y) cs).1) (fun _ => none) x

theorem labelRead_table (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) (x : Fin n) :
    (labelRead xs get cs j L x).1 = (Radial.indexedLabels xs get cs j L).1 x ∧
    (labelRead xs get cs j L x).2 ≤ xs.length * vertexFee n := by
  obtain ⟨e,c⟩ := memoRead_spec xs
    (fun y => (Radial.meterFirst (Radial.probeAt get j L y) cs).1) (fun _ => none) x
  refine ⟨?_,c⟩
  rw [labelRead,e]
  simp only [Radial.indexedLabels,Radial.meterMemo,memo,List.map_map,Function.comp_def]

theorem labelRead_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (cs : List (Fin n)) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (x : Fin n) :
    let d := (readMatrix xs read).1
    let a := labelRead xs (Radial.meterMatrix xs read).1 cs j L x
    a.1 = firstCenter (fun y => (Radial.test (d y x) j L).1.1) cs ∧
    a.2 ≤ xs.length * vertexFee n := by
  intro d a
  obtain ⟨e,c⟩ := labelRead_table xs (Radial.meterMatrix xs read).1 cs j L x
  obtain ⟨f,_⟩ := Radial.indexedLabels_spec all read m k Z cs j L hj hl
  refine ⟨?_,c⟩
  change (labelRead xs (Radial.meterMatrix xs read).1 cs j L x).1 = _
  rw [e,f,memo_eq all]

/-- Compare two labels with the binary vertex test. -/
def labelTest : Option (Fin n) → Option (Fin n) → Bool × ℕ
  | none, none => (true,1)
  | some u, some v => (vertexTest u v,vertexFee n)
  | _, _ => (false,1)

theorem labelTest_spec (a c : Option (Fin n)) :
    ((labelTest a c).1 = true ↔ a = c) ∧ (labelTest a c).2 ≤ vertexFee n := by
  have one : 1 ≤ vertexFee n := by unfold vertexFee; omega
  cases a <;> cases c <;> simp [labelTest,vertexTest_spec,one]

/-- The child set of centre `c`: the vertices of `U` with the label of `c`.
Each label is read through `look`. -/
def classScan (xs : List (Fin n)) (U : Finset (Fin n))
    (look : Fin n → Option (Fin n) × ℕ) (c : Fin n) :=
  let lc := look c
  let rows := (enumerate xs U).map (fun v =>
    let lv := look v
    let t := labelTest lv.1 lc.1
    (v,t.1,lv.2+t.2))
  (((rows.filter (fun r => r.2.1)).map Prod.fst).toFinset,
    lc.2+(rows.map (fun r => r.2.2)).sum)

theorem enumerate_length {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) : (enumerate xs U).length = U.card := by
  have clean : (enumerate xs U).Nodup := nd.filter _
  rw [← List.toFinset_card_of_nodup clean,enum_eq all]

theorem sum_le_length {α : Type*} (l : List α) (f : α → ℕ) (C : ℕ) (h : ∀ x ∈ l, f x ≤ C) :
    (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ C]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Proof by the local model Kimina-Prover-Preview-Distill-7B (Q4_K_M), attempt 0 in
`work/claude-pivot/attempts-words/keep_fst-0.lean`. Its `<;> aesop` was put on its own
line to satisfy the strict linter; nothing else was changed. -/
theorem keep_fst {α : Type*} (l : List α) (t : α → Bool) (c : α → ℕ) :
    ((l.map (fun v => (v,t v,c v))).filter (fun r => r.2.1)).map Prod.fst = l.filter t := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    simp [List.map_cons, List.filter_cons, ih]
    aesop

theorem classScan_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (look : Fin n → Option (Fin n) × ℕ)
    (lab : Fin n → Option (Fin n)) (C : ℕ) (h : ∀ v, (look v).1 = lab v ∧ (look v).2 ≤ C)
    (c : Fin n) :
    (classScan xs U look c).1 = U.filter (fun v => lab v = lab c) ∧
    (classScan xs U look c).2 ≤ (U.card+1) * (C+vertexFee n) := by
  constructor
  · simp only [classScan,keep_fst]
    ext v
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter,enumerate,all,
      decide_eq_true_eq,true_and,(labelTest_spec _ _).1,(h _).1]
  · simp only [classScan,List.map_map,Function.comp_def]
    have s := sum_le_length (enumerate xs U)
      (fun v => (look v).2+(labelTest (look v).1 (look c).1).2) (C+vertexFee n)
      (fun v _ => Nat.add_le_add (h v).2 (labelTest_spec _ _).2)
    rw [enumerate_length all nd] at s
    have hc := (h c).2
    rw [Nat.succ_mul]
    omega

/-- `jobs` with every label read and comparison charged. -/
def meterJobs (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (look : Pass (Fin n) → Fin n → Option (Fin n) × ℕ) :=
  let rows := ps.flatMap fun p => (enumerate xs p.2).map fun c => classScan xs U (look p) c
  (rows.map Prod.fst,(rows.map Prod.snd).sum)

theorem meterJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (look : Pass (Fin n) → Fin n → Option (Fin n) × ℕ) (C : ℕ)
    (h : ∀ p ∈ ps, ∀ v, (look p v).1 = p.1 v ∧ (look p v).2 ≤ C) :
    (meterJobs xs U ps look).1 = jobs xs U ps ∧
    (meterJobs xs U ps look).2 ≤
      (ps.map (fun p => p.2.card)).sum * ((U.card+1)*(C+vertexFee n)) := by
  induction ps with
  | nil => simp [meterJobs,jobs]
  | cons p ps ih =>
    obtain ⟨e,c⟩ := ih (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    simp only [meterJobs,jobs,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,List.map_cons,List.sum_cons] at e c ⊢
    constructor
    · rw [e]
      congr 1
      apply List.map_congr_left
      intro x _
      exact (classScan_spec all nd U (look p) p.1 C hp x).1
    · rw [Nat.add_mul]
      refine Nat.add_le_add ?_ c
      have s := sum_le_length (enumerate xs p.2)
        (fun x => (classScan xs U (look p) x).2) ((U.card+1)*(C+vertexFee n))
        (fun x _ => (classScan_spec all nd U (look p) p.1 C hp x).2)
      rwa [enumerate_length all nd] at s


end Lookups

section Compile

/-! ## Word tables on the flat binary memory -/

variable {N b w : ℕ} {σ : Type*}

/-- An ideal table of `N` words. -/
abbrev Table (N : ℕ) := Fin N → ℕ
/-- Read a word, or write a value whose low `b` bits are stored. -/
abbrev Ask (N : ℕ) := Fin N × Option ℕ
/-- A program over the table may choose every request from all earlier replies. -/
abbrev Program (N : ℕ) (σ : Type*) := σ → Option (Ask N × (ℕ → σ))

/-- The value a request returns and leaves in its word. -/
def wordValue (b : ℕ) (t : Table N) (q : Ask N) : ℕ := (q.2.getD (t q.1)) % 2^b

def wordRun (b : ℕ) (P : Program N σ) : ℕ → σ → Table N → σ × Table N
  | 0, s, t => (s,t)
  | k+1, s, t =>
    match P s with
    | none => (s,t)
    | some (q,next) => wordRun b P k (next (wordValue b t q)) (Function.update t q.1 (wordValue b t q))

/-- Bit `j` of word `i` sits at address `base + i*b + j`. -/
def wordSlot (base b i j : ℕ) := base + i*b + j

def wordAddr (w x : ℕ) : Addr w := ⟨x % 2^w,Nat.mod_lt _ (Nat.two_pow_pos w)⟩

def Lays (base b : ℕ) (m : Image w) (t : Table N) : Prop :=
  (∀ i, t i < 2^b) ∧ ∀ (i : Fin N) j, j < b → m (wordAddr w (wordSlot base b i j)) = (t i).testBit j

/-- Between word requests the compiled controller is idle. During one it
holds the word, the write value, the bit position and the bits read so far. -/
inductive Phase (N : ℕ) (σ : Type*)
  | idle (s : σ)
  | busy (i : Fin N) (v : Option ℕ) (j acc : ℕ) (next : ℕ → σ)

def bitAsk (base b : ℕ) (i : Fin N) (v : Option ℕ) (j : ℕ) : Request w :=
  (wordAddr w (wordSlot base b i j),v.map (fun x => x.testBit j))

def after (b : ℕ) (i : Fin N) (v : Option ℕ) (j acc : ℕ) (next : ℕ → σ) (r : Bool) :
    Phase N σ :=
  let acc' := acc + if r then 2^j else 0
  if j+1 < b then .busy i v (j+1) acc' next else .idle (next acc')

/-- Each word request becomes exactly `b` bit requests. -/
def compile (base b : ℕ) (P : Program N σ) : Controller w (Phase N σ)
  | .idle s =>
    match P s with
    | none => none
    | some ((i,v),next) => some (bitAsk base b i v 0,after b i v 0 0 next)
  | .busy i v j acc next => some (bitAsk base b i v j,after b i v j acc next)

theorem ideal_stop (step : Controller w σ) (s : σ) (m : Image w) (h : step s = none) (k : ℕ) :
    ideal step k s m = (s,m) := by
  cases k with
  | zero => rfl
  | succ k => simp [ideal,h]

theorem ideal_add (step : Controller w σ) (a c : ℕ) (s : σ) (m : Image w) :
    ideal step (a+c) s m = ideal step c (ideal step a s m).1 (ideal step a s m).2 := by
  induction a generalizing s m with
  | zero => simp [ideal]
  | succ a ih =>
    rw [Nat.add_right_comm]
    cases e : step s with
    | none =>
      rw [ideal_stop step s m e,ideal_stop step s m e]
      exact (ideal_stop step s m e c).symm
    | some p =>
      obtain ⟨q,next⟩ := p
      simp only [ideal,e]
      exact ih _ _

theorem slot_lt {base : ℕ} (fit : base + N*b ≤ 2^w) (i : Fin N) {j : ℕ} (hj : j < b) :
    wordSlot base b i j < 2^w := by
  unfold wordSlot
  have : (i.val+1)*b ≤ N*b := Nat.mul_le_mul_right _ i.isLt
  rw [Nat.succ_mul] at this
  omega

theorem addr_inj {base : ℕ} (fit : base + N*b ≤ 2^w) (i i' : Fin N) {j j' : ℕ}
    (hj : j < b) (hj' : j' < b)
    (e : wordAddr w (wordSlot base b i j) = wordAddr w (wordSlot base b i' j')) :
    i = i' ∧ j = j' := by
  have v := congrArg Fin.val e
  simp only [wordAddr,Nat.mod_eq_of_lt (slot_lt fit i hj),
    Nat.mod_eq_of_lt (slot_lt fit i' hj')] at v
  unfold wordSlot at v
  have hb : 0 < b := by omega
  have d : (i.val*b+j)/b = (i'.val*b+j')/b := by rw [show i.val*b+j = i'.val*b+j' by omega]
  have r : (i.val*b+j)%b = (i'.val*b+j')%b := by rw [show i.val*b+j = i'.val*b+j' by omega]
  rw [Nat.add_comm (i.val*b),Nat.add_comm (i'.val*b),Nat.add_mul_div_right _ _ hb,
    Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hj'] at d
  rw [Nat.add_comm (i.val*b),Nat.add_comm (i'.val*b),Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at r
  exact ⟨Fin.ext (by omega),r⟩

theorem bits_step (val j : ℕ) :
    val % 2^j + (if val.testBit j then 2^j else 0) = val % 2^(j+1) := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (val / 2^j) with h | h <;> simp [h]

/-- One word request, from bit `j` to the end of the word. -/
theorem busy_run {base : ℕ} (fit : base + N*b ≤ 2^w) (P : Program N σ) (t : Table N)
    (ht : ∀ i, t i < 2^b) (i : Fin N) (v : Option ℕ) (next : ℕ → σ)
    (val : ℕ) (hval : val < 2^b) (src : ∀ j < b, (v.getD (t i)).testBit j = val.testBit j) :
    ∀ r j acc (m : Image w), j + r = b → j < b → acc = val % 2^j →
      (∀ (i' : Fin N) u, u < b → m (wordAddr w (wordSlot base b i' u)) =
        if i' = i ∧ j ≤ u then (t i).testBit u else (Function.update t i val i').testBit u) →
      ∃ m', ideal (compile base b P) r (.busy i v j acc next) m = (.idle (next val),m') ∧
        Lays base b m' (Function.update t i val) := by
  intro r
  induction r with
  | zero => intro j acc m e hj; omega
  | succ r ih =>
    intro j acc m e hj ha mid
    let q : Request w := bitAsk base b i v j
    let a := respond m q
    have reply : a.1 = val.testBit j := by
      cases v with
      | none =>
        have h := mid i j hj
        simp only [and_self,le_refl,if_true] at h
        simpa [a,q,respond,bitAsk,h] using src j hj
      | some x => simpa [a,q,respond,bitAsk] using src j hj
    have mid' : ∀ (i' : Fin N) u, u < b → a.2 (wordAddr w (wordSlot base b i' u)) =
        if i' = i ∧ j+1 ≤ u then (t i).testBit u else (Function.update t i val i').testBit u := by
      intro i' u hu
      by_cases same : i' = i ∧ u = j
      · obtain ⟨rfl,rfl⟩ := same
        have lhs : a.2 (wordAddr w (wordSlot base b i' u)) = val.testBit u := by
          cases v with
          | none =>
            have h := mid i' u hu
            simp only [and_self,le_refl,if_true] at h
            simp only [a,q,respond,bitAsk,Option.map_none]
            rw [h]
            simpa using src u hu
          | some x =>
            simp only [a,q,respond,bitAsk,Option.map_some,Function.update_self]
            simpa using src u hu
        rw [lhs]
        simp
      · have ne : wordAddr w (wordSlot base b i' u) ≠ wordAddr w (wordSlot base b i j) :=
          fun h => same (addr_inj fit i' i hu hj h)
        have keep : a.2 (wordAddr w (wordSlot base b i' u)) = m (wordAddr w (wordSlot base b i' u)) := by
          cases v with
          | none => rfl
          | some x =>
            simp only [a,q,respond,bitAsk,Option.map_some]
            exact Function.update_of_ne ne _ _
        rw [keep,mid i' u hu]
        by_cases hi : i' = i
        · subst hi
          have hu' : u ≠ j := fun h => same ⟨rfl,h⟩
          by_cases hl : j ≤ u
          · simp [hl,show j+1 ≤ u by omega]
          · simp [hl,show ¬ j+1 ≤ u by omega]
        · simp [hi]
    have acc' : acc + (if a.1 then 2^j else 0) = val % 2^(j+1) := by
      rw [reply,ha,bits_step]
    have step : ideal (compile base b P) (r+1) (.busy i v j acc next) m =
        ideal (compile base b P) r (after b i v j acc next a.1) a.2 := by
      simp only [ideal,compile]
      rfl
    rw [step]
    simp only [after,acc']
    split
    · exact ih (j+1) _ a.2 (by omega) (by assumption) rfl mid'
    · have r0 : r = 0 := by omega
      have jb : j+1 = b := by omega
      subst r0
      refine ⟨a.2,?_,?_⟩
      · rw [jb,Nat.mod_eq_of_lt hval]
        rfl
      · refine ⟨?_,?_⟩
        · intro i'
          by_cases hi : i' = i
          · subst hi; simpa using hval
          · simpa [hi] using ht i'
        · intro i' u hu
          rw [mid' i' u hu]
          simp [show ¬ j+1 ≤ u by omega]

/-- A compiled run of `k` word requests takes `k*b` bit requests. -/
theorem compile_run {base : ℕ} (fit : base + N*b ≤ 2^w) (hb : 0 < b) (P : Program N σ) :
    ∀ k s (t : Table N) (m : Image w), Lays base b m t →
      ∃ m', ideal (compile base b P) (k*b) (.idle s) m = (.idle (wordRun b P k s t).1,m') ∧
        Lays base b m' (wordRun b P k s t).2 := by
  intro k
  induction k with
  | zero => intro s t m lay; exact ⟨m,by simp [ideal,wordRun],by simpa [wordRun] using lay⟩
  | succ k ih =>
    intro s t m lay
    rw [Nat.succ_mul,Nat.add_comm,ideal_add]
    cases e : P s with
    | none =>
      have stop : compile (w := w) base b P (.idle s) = none := by simp [compile,e]
      rw [ideal_stop _ _ _ stop,ideal_stop _ _ _ stop]
      exact ⟨m,by simp [wordRun,e],by simpa [wordRun,e] using lay⟩
    | some p =>
      obtain ⟨⟨i,v⟩,next⟩ := p
      let val := wordValue b t (i,v)
      have hval : val < 2^b := Nat.mod_lt _ (Nat.two_pow_pos b)
      have src : ∀ j < b, (v.getD (t i)).testBit j = val.testBit j := by
        intro j hj
        simp [val,wordValue,Nat.testBit_mod_two_pow,hj]
      have first : ideal (compile (w := w) base b P) b (.idle s) m =
          ideal (compile base b P) b (.busy i v 0 0 next) m := by
        obtain ⟨c,rfl⟩ : ∃ c, b = c+1 := ⟨b-1,by omega⟩
        simp only [ideal,compile,e]
      obtain ⟨m1,run1,lay1⟩ := busy_run fit P t lay.1 i v next val hval src b 0 0 m
        (by omega) hb (by rw [pow_zero,Nat.mod_one]) (by
          intro i' u hu
          by_cases hi : i' = i
          · subst hi; simp [lay.2 i' u hu]
          · simp [hi,lay.2 i' u hu])
      rw [first,run1]
      obtain ⟨m2,run2,lay2⟩ := ih (next val) (Function.update t i val) m1 lay1
      refine ⟨m2,?_,?_⟩
      · simpa [wordRun,e,val] using run2
      · simpa [wordRun,e,val] using lay2

/-- The same run on Codex's flat binary log, with the `simulate_spec` charge. -/
theorem compile_simulate {base : ℕ} (fit : base + N*b ≤ 2^w) (hb : 0 < b) (P : Program N σ)
    (k : ℕ) (s : σ) (t : Table N) {m : Image w} {h : Tape} (ok : Holds m h)
    (lay : Lays base b m t) {limit : ℕ} (room : h.length + k*b*(w+1) ≤ limit) :
    let a := wordRun b P k s t
    let z := simulate (compile (w := w) base b P) (k*b) (.idle s) h
    z.1.1 = .idle a.1 ∧ (∃ m' : Image w, Holds m' z.1.2 ∧ Lays base b m' a.2) ∧
      z.1.2.length ≤ limit ∧ z.2 ≤ k*b*(limit+w+3)+1 := by
  intro a z
  obtain ⟨eq,hold,len,cost⟩ := simulate_spec (compile base b P) (k*b) (.idle s) ok room
  obtain ⟨m',run,lay'⟩ := compile_run fit hb P k s t m lay
  rw [run] at eq hold
  exact ⟨eq,⟨m',hold,lay'⟩,len,cost⟩


/-- A region past the seeded index tapes is an all-zero table. Use
`base := bits.length` to place a table after the tapes that `boot` loads. -/
theorem contents_lays {base : ℕ} (s : Tape) (fit : base + N*b ≤ 2^w) (past : s.length ≤ base) :
    Lays (w := w) base b (contents 0 s) (fun _ : Fin N => 0) := by
  refine ⟨fun _ => Nat.two_pow_pos b,fun i j hj => ?_⟩
  have lt := slot_lt fit i hj
  have far : s.length ≤ wordSlot base b i j := by unfold wordSlot; omega
  simp only [contents,wordAddr,Nat.mod_eq_of_lt lt,Nat.zero_le,if_true,Nat.sub_zero,
    Nat.zero_testBit,List.getElem?_eq_none far,Option.getD_none]

end Compile

/-! ## The first-centre label table on the flat binary memory -/

section LabelTape
variable {n : ℕ}

/-- `none` is coded as `0` and `some u` as `u+1`. -/
def labelCode : Option (Fin n) → ℕ
  | none => 0
  | some u => u.val+1

def labelDecode (n : ℕ) : ℕ → Option (Fin n)
  | 0 => none
  | k+1 => if h : k < n then some ⟨k,h⟩ else none

theorem decode_code (a : Option (Fin n)) : labelDecode n (labelCode a) = a := by
  cases a with
  | none => rfl
  | some u => simp [labelCode,labelDecode,u.isLt]

def labelWidth (n : ℕ) := (n+1).size

theorem labelWidth_pos (n : ℕ) : 0 < labelWidth n := Nat.size_pos.mpr (Nat.succ_pos n)

theorem code_lt (a : Option (Fin n)) : labelCode a < 2^labelWidth n := by
  have h := Nat.lt_size_self (n+1)
  cases a with
  | none => exact Nat.two_pow_pos _
  | some u =>
    show u.val+1 < 2^(n+1).size
    have := u.isLt
    omega

/-- Write the label of every vertex in the list, one word each. -/
def storeLabels (lab : Fin n → Option (Fin n)) : Program n (List (Fin n))
  | [] => none
  | v::vs => some ((v,some (labelCode (lab v))),fun _ => vs)

theorem store_run (b : ℕ) (lab : Fin n → Option (Fin n)) (vs : List (Fin n)) (t : Table n)
    (i : Fin n) :
    (wordRun b (storeLabels lab) vs.length vs t).2 i =
      if i ∈ vs then labelCode (lab i) % 2^b else t i := by
  induction vs generalizing t with
  | nil => simp [wordRun]
  | cons v vs ih =>
    simp only [List.length_cons,wordRun,storeLabels,ih,wordValue,Option.getD_some,
      List.mem_cons]
    by_cases hi : i = v
    · subst hi; simp
    · simp [hi,Function.update_of_ne hi]

/-- Read the word of one vertex. -/
def readLabel (x : Fin n) : Program n (Option ℕ)
  | none => some ((x,none),fun r => some r)
  | some _ => none

theorem read_run (b : ℕ) (x : Fin n) (t : Table n) (ht : t x < 2^b) :
    wordRun b (readLabel x) 1 none t = (some (t x),t) := by
  simp [wordRun,readLabel,wordValue,Nat.mod_eq_of_lt ht]

theorem blank_lays (base b : ℕ) : Lays (w := w) (N := N) base b (fun _ => false) (fun _ => 0) :=
  ⟨fun _ => Nat.two_pow_pos b,fun _ j _ => by simp⟩

/-- Store all `n` labels and read back the label of `x`, on a blank flat log
with address width `(n*b).size`. Both phases run through `simulate`. -/
theorem labels_tape (lab : Fin n → Option (Fin n)) (x : Fin n) :
    let b := labelWidth n
    let w := (n*b).size
    let st := simulate (compile (w := w) 0 b (storeLabels lab)) (n*b)
      (.idle (List.finRange n)) []
    let rd := simulate (compile (w := w) 0 b (readLabel x)) b (.idle none) st.1.2
    (∃ r, rd.1.1 = .idle (some r) ∧ labelDecode n r = lab x) ∧
      st.2 ≤ History.fee w (n*b) ∧ rd.2 ≤ b*(n*b*(w+1)+b*(w+1)+w+3)+1 := by
  intro b w st rd
  have hb := labelWidth_pos n
  have fit : 0 + n*b ≤ 2^w := by rw [zero_add]; exact (Nat.lt_size_self (n*b)).le
  have len : (List.finRange n).length = n := List.length_finRange
  obtain ⟨e1,⟨m1,ok1,lay1⟩,l1,c1⟩ := compile_simulate (w := w) fit hb (storeLabels lab) n
    (List.finRange n) (fun _ => 0) History.blank (blank_lays 0 b) (limit := n*b*(w+1)) (by simp)
  set T := (wordRun b (storeLabels lab) n (List.finRange n) (fun _ => 0)).2 with hT
  have tx : T x = labelCode (lab x) := by
    have := store_run b lab (List.finRange n) (fun _ => 0) x
    rw [len] at this
    rw [hT,this,if_pos (List.mem_finRange x),Nat.mod_eq_of_lt (code_lt (lab x))]
  have read := compile_simulate (w := w) fit hb (readLabel x) 1 none T ok1 lay1
    (limit := n*b*(w+1)+b*(w+1)) (by rw [one_mul]; exact Nat.add_le_add_right l1 _)
  simp only [one_mul,read_run b x T (by rw [tx]; exact code_lt (lab x))] at read
  obtain ⟨e2,_,_,c2⟩ := read
  refine ⟨⟨T x,e2,by rw [tx,decode_code]⟩,c1,?_⟩
  calc rd.2 ≤ b*(n*b*(w+1)+b*(w+1)+w+3)+1 := c2
    _ = _ := rfl

/-- With the labels that `indexedLabels` stores, the value read back from the
tape is the first centre whose threshold test accepts `x`. -/
theorem firstLabels_tape {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (cs : List (Fin n)) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (x : Fin n) :
    let d := (readMatrix xs read).1
    let lab := (Radial.indexedLabels xs (Radial.meterMatrix xs read).1 cs j L).1
    let b := labelWidth n
    let w := (n*b).size
    let st := simulate (compile (w := w) 0 b (storeLabels lab)) (n*b)
      (.idle (List.finRange n)) []
    let rd := simulate (compile (w := w) 0 b (readLabel x)) b (.idle none) st.1.2
    ∃ r, rd.1.1 = .idle (some r) ∧
      labelDecode n r = firstCenter (fun y => (Radial.test (d y x) j L).1.1) cs := by
  intro d lab b w st rd
  obtain ⟨⟨r,e,dec⟩,_⟩ := labels_tape lab x
  refine ⟨r,e,?_⟩
  rw [dec]
  obtain ⟨f,_⟩ := Radial.indexedLabels_spec all read m k Z cs j L hj hl
  change (Radial.indexedLabels xs (Radial.meterMatrix xs read).1 cs j L).1 x = _
  rw [f,memo_eq all]

theorem tape_poly (H : ℕ) (h : 2 ≤ H) :
    H^2*(H^2*(H^2+1)+H^2+3)+1 + (H*(H^2*(H^2+1)+H*(H^2+1)+H^2+3)+1) ≤ H^8 := by
  have h1 : 2*H ≤ H^2 := by nlinarith
  have h3 : 2*H^3 ≤ H^4 := by nlinarith
  have h5 : 2*H^5 ≤ H^6 := by nlinarith [pow_pos (show 0 < H by omega) 4]
  have h6 : 4*H^6 ≤ H^8 := by nlinarith [pow_pos (show 0 < H by omega) 6]
  have h4 : 2*H^4 ≤ H^5 := by nlinarith [pow_pos (show 0 < H by omega) 3]
  have h2 : 2*H^2 ≤ H^3 := by nlinarith
  ring_nf
  nlinarith

/-- Storing all labels and one read cost at most `(n+2)^8` in this model. -/
theorem labels_tape_le (lab : Fin n → Option (Fin n)) (x : Fin n) :
    let b := labelWidth n
    let w := (n*b).size
    let st := simulate (compile (w := w) 0 b (storeLabels lab)) (n*b)
      (.idle (List.finRange n)) []
    let rd := simulate (compile (w := w) 0 b (readLabel x)) b (.idle none) st.1.2
    st.2 + rd.2 ≤ (n+2)^8 := by
  intro b w st rd
  obtain ⟨_,c1,c2⟩ := labels_tape lab x
  have c1' : st.2 ≤ History.fee w (n*b) := c1
  have c2' : rd.2 ≤ b*(n*b*(w+1)+b*(w+1)+w+3)+1 := c2
  have hb : b ≤ n+2 := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (by omega)
  have hk : n*b ≤ (n+2)^2 := by
    have : b ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    nlinarith
  have hw : w ≤ (n+2)^2 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have a : History.fee w (n*b) ≤ (n+2)^2*((n+2)^2*((n+2)^2+1)+(n+2)^2+3)+1 := by
    unfold History.fee; gcongr
  have c : b*(n*b*(w+1)+b*(w+1)+w+3)+1 ≤
      (n+2)*((n+2)^2*((n+2)^2+1)+(n+2)*((n+2)^2+1)+(n+2)^2+3)+1 := by
    gcongr
  have p := tape_poly (n+2) (by omega)
  omega

end LabelTape

#print axioms vertexFetch_spec
#print axioms memoRead_spec
#print axioms labelRead_spec
#print axioms labelTest_spec
#print axioms classScan_spec
#print axioms meterJobs_spec
#print axioms compile_run
#print axioms compile_simulate
#print axioms labels_tape
#print axioms firstLabels_tape
#print axioms labels_tape_le
#print axioms contents_lays
end CorrelationClustering.Astra.Exec.Bits.Words
