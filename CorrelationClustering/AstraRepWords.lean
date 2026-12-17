import CorrelationClustering.AstraLabelWords
import CorrelationClustering.AstraFastTree

/-!
# Tree representatives: charged lookups and quick-find on the flat binary log

Claude Code, 14 December 2026, for the tree-representatives piece of queue item 2.

* `repSweep` runs Kruskal's `sweep` with its representative tables kept as
  association lists. Every lookup is a `vertexFetch` and every comparison a
  `vertexTest`. `repSweep_spec` gives the same forest as `sweep` and a concrete
  charge, and `repSweep_tree` starts from the identity table as the
  executables do.
* `findProgram` is quick-find Kruskal over a table of words: two reads per
  pair and a read and a write per vertex on a merge. `find_run` matches
  `kruskal` on the forest and on the final table.
* `kruskal_tape` stores the identity table and runs `findProgram` through
  `compile` and `simulate` on a blank flat log.

As in `History.simulate_spec`, the controller's own work (holding the forest,
choosing the next request) is not charged here.
-/

namespace CorrelationClustering.Astra.Exec.Bits.Words
open History

variable {n : ℕ}

/-! ## Charged representative lookups in `sweep` -/

section Lookups

/-- One representative query on an association-list table. A missing key is its
own representative, as in `memo … id`. -/
def repLook (tab : List (Fin n × Fin n)) (x : Fin n) : Fin n × ℕ := vertexFetch x x tab

/-- The new representative of `x` after merging the class of `b` into that of `a`. -/
def mergeLook (tab : List (Fin n × Fin n)) (a b x : Fin n) : Fin n × ℕ :=
  let rx := repLook tab x
  let rb := repLook tab b
  let ra := repLook tab a
  (if vertexTest rx.1 rb.1 then ra.1 else rx.1,rx.2+rb.2+ra.2+vertexFee n)

/-- `sweep` with every lookup and comparison charged. -/
def repSweep (xs : List (Fin n)) :
    List (Fin n × Fin n) → Finset (Sym2 (Fin n)) → List (Fin n × Fin n) →
      Finset (Sym2 (Fin n)) × ℕ
  | [], F, _ => (F,0)
  | (a,b) :: ps, F, tab =>
    let ra := repLook tab a
    let rb := repLook tab b
    let c := ra.2+rb.2+vertexFee n
    if vertexTest ra.1 rb.1 then
      let out := repSweep xs ps F tab
      (out.1,c+out.2)
    else
      let rows := xs.map (fun x => (x,mergeLook tab a b x))
      let out := repSweep xs ps (insert s(a,b) F) (rows.map (fun r => (r.1,r.2.1)))
      (out.1,c+(rows.map (fun r => r.2.2)).sum+out.2)

theorem repLook_spec (tab : List (Fin n × Fin n)) (x : Fin n) :
    (repLook tab x).1 = Exec.fetch x x tab ∧ (repLook tab x).2 ≤ tab.length * vertexFee n :=
  vertexFetch_spec x x tab

theorem test_iff (u v : Fin n) : vertexTest u v = decide (u = v) := by
  cases h : vertexTest u v
  · exact (decide_eq_false (fun e => by simp [(vertexTest_spec u v).mpr e] at h)).symm
  · exact (decide_eq_true ((vertexTest_spec u v).mp h)).symm

theorem mergeLook_spec (tab : List (Fin n × Fin n)) (a b x : Fin n) :
    (mergeLook tab a b x).1 = mergeRep (fun y => Exec.fetch y y tab) a b x ∧
    (mergeLook tab a b x).2 ≤ (3*tab.length+1) * vertexFee n := by
  obtain ⟨ex,cx⟩ := repLook_spec tab x
  obtain ⟨eb,cb⟩ := repLook_spec tab b
  obtain ⟨ea,ca⟩ := repLook_spec tab a
  constructor
  · simp only [mergeLook,mergeRep,test_iff,ex,eb,ea,decide_eq_true_eq]
  · simp only [mergeLook]
    rw [Nat.add_mul,Nat.mul_assoc]
    omega

/-- The concrete price of one pair: two lookups, one test, and on a merge
three lookups and one test per listed vertex. -/
def pairFee (N n : ℕ) := (3*N*N+3*N+1) * vertexFee n

theorem repSweep_spec (xs : List (Fin n)) (ps : List (Fin n × Fin n))
    (F : Finset (Sym2 (Fin n))) (tab : List (Fin n × Fin n)) (len : tab.length = xs.length) :
    (repSweep xs ps F tab).1 = (sweep xs ps F (fun y => Exec.fetch y y tab)).1 ∧
    (repSweep xs ps F tab).2 ≤ ps.length * pairFee xs.length n := by
  induction ps generalizing F tab with
  | nil => simp [repSweep,sweep]
  | cons q ps ih =>
    obtain ⟨a,b⟩ := q
    obtain ⟨ea,ca⟩ := repLook_spec tab a
    obtain ⟨eb,cb⟩ := repLook_spec tab b
    rw [len] at ca cb
    have pay : ∀ (s : ℕ), s ≤ ps.length * pairFee xs.length n →
        (repLook tab a).2+(repLook tab b).2+vertexFee n+s ≤
          (ps.length+1) * pairFee xs.length n - xs.length*((3*xs.length+1)*vertexFee n) := by
      intro s hs
      unfold pairFee at hs ⊢
      have e : (ps.length+1) * ((3*xs.length*xs.length+3*xs.length+1) * vertexFee n) -
          xs.length*((3*xs.length+1)*vertexFee n) =
          ps.length * ((3*xs.length*xs.length+3*xs.length+1) * vertexFee n) +
            (2*xs.length+1)*vertexFee n := by
        have : xs.length*((3*xs.length+1)*vertexFee n) ≤
            (3*xs.length*xs.length+3*xs.length+1) * vertexFee n := by
          rw [← Nat.mul_assoc]; apply Nat.mul_le_mul_right; nlinarith
        rw [Nat.succ_mul]
        rw [show (3*xs.length*xs.length+3*xs.length+1) * vertexFee n =
          xs.length*((3*xs.length+1)*vertexFee n) + (2*xs.length+1)*vertexFee n by ring]
        omega
      rw [e]
      nlinarith
    rw [repSweep,sweep,List.length_cons]
    simp only [test_iff,ea,eb,decide_eq_true_eq]
    split
    · obtain ⟨e,c⟩ := ih F tab len
      refine ⟨e,?_⟩
      have := pay _ c
      omega
    · set rows := xs.map (fun x => (x,mergeLook tab a b x)) with hrows
      have len' : (rows.map (fun r => (r.1,r.2.1))).length = xs.length := by simp [rows]
      obtain ⟨e,c⟩ := ih (insert s(a,b) F) (rows.map (fun r => (r.1,r.2.1))) len'
      have table : (fun y => Exec.fetch y y (rows.map (fun r => (r.1,r.2.1)))) =
          memo xs (mergeRep (fun y => Exec.fetch y y tab) a b) id := by
        funext y
        simp only [rows,memo,List.map_map,Function.comp_def,id,(mergeLook_spec tab a b _).1]
      have merge : (rows.map (fun r => r.2.2)).sum ≤ xs.length*((3*xs.length+1)*vertexFee n) := by
        have s := sum_le_length xs (fun x => (mergeLook tab a b x).2)
          ((3*xs.length+1)*vertexFee n) (fun x _ => by
            have := (mergeLook_spec tab a b x).2
            rwa [len] at this)
        simpa [rows,List.map_map,Function.comp_def] using s
      refine ⟨by rw [e,table],?_⟩
      have := pay _ c
      have big : xs.length*((3*xs.length+1)*vertexFee n) ≤
          (ps.length+1) * pairFee xs.length n := by
        unfold pairFee
        rw [← Nat.mul_assoc]
        calc xs.length*(3*xs.length+1)*vertexFee n
            ≤ (3*xs.length*xs.length+3*xs.length+1) * vertexFee n := by
              apply Nat.mul_le_mul_right; nlinarith
          _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      change (repLook tab a).2+(repLook tab b).2+vertexFee n+(rows.map (fun r => r.2.2)).sum+_ ≤ _
      omega

theorem fetch_self (l : List (Fin n)) (y : Fin n) :
    Exec.fetch y y (l.map (fun x => (x,x))) = y := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Exec.fetch]
    split
    · assumption
    · exact ih

/-- From the identity table, as `fastTree` and the indexed tree start. -/
theorem repSweep_tree {xs : List (Fin n)} (all : ∀ x, x ∈ xs) (ps : List (Fin n × Fin n)) :
    let a := repSweep xs ps ∅ (xs.map (fun x => (x,x)))
    a.1 = (kruskal ps ∅ id).1 ∧ a.1 = (sweep xs ps ∅ id).1 ∧
      a.2 ≤ ps.length * pairFee xs.length n := by
  intro a
  have ident : (fun y => Exec.fetch y y (xs.map (fun x => (x,x)))) = id :=
    funext (fetch_self xs)
  obtain ⟨e,c⟩ := repSweep_spec xs ps ∅ (xs.map (fun x => (x,x))) (by simp)
  rw [ident] at e
  exact ⟨e.trans (sweep_spec all ps ∅ id).1,e,c⟩

end Lookups

/-! ## Quick-find Kruskal over a word table -/

section QuickFind

variable {N b : ℕ} {σ : Type*}

theorem wordRun_stop (P : Program N σ) (s : σ) (t : Table N) (h : P s = none) (k : ℕ) :
    wordRun b P k s t = (s,t) := by
  cases k with
  | zero => rfl
  | succ k => simp [wordRun,h]

theorem wordRun_add (P : Program N σ) (a c : ℕ) (s : σ) (t : Table N) :
    wordRun b P (a+c) s t = wordRun b P c (wordRun b P a s t).1 (wordRun b P a s t).2 := by
  induction a generalizing s t with
  | zero => simp [wordRun]
  | succ a ih =>
    rw [Nat.add_right_comm]
    cases e : P s with
    | none => rw [wordRun_stop P s t e,wordRun_stop P s t e,wordRun_stop P s t e]
    | some p =>
      obtain ⟨q,next⟩ := p
      simp only [wordRun,e]
      exact ih _ _

theorem run_read (P : Program N σ) (k : ℕ) (s : σ) (t : Table N) (x : Fin N)
    (next : ℕ → σ) (h : P s = some ((x,none),next)) (ht : t x < 2^b) :
    wordRun b P (k+1) s t = wordRun b P k (next (t x)) t := by
  simp [wordRun,h,wordValue,Nat.mod_eq_of_lt ht]

theorem run_write (P : Program N σ) (k : ℕ) (s : σ) (t : Table N) (x : Fin N) (v : ℕ)
    (next : ℕ → σ) (h : P s = some ((x,some v),next)) (hv : v < 2^b) :
    wordRun b P (k+1) s t = wordRun b P k (next v) (Function.update t x v) := by
  simp [wordRun,h,wordValue,Nat.mod_eq_of_lt hv]

/-- The states of quick-find Kruskal. The forest is held by the controller,
the representative table by the word memory. -/
inductive FindState (n : ℕ)
  | pair (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n)))
  | second (b : Fin n) (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n))) (a : Fin n) (ra : ℕ)
  | relabel (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n))) (ra rb : ℕ)
      (x : Fin n) (rest : List (Fin n))
  | store (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n))) (ra rb : ℕ)
      (x : Fin n) (rest : List (Fin n)) (v : ℕ)

def resume (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n))) (ra rb : ℕ) :
    List (Fin n) → FindState n
  | [] => .pair ps F
  | x :: rest => .relabel ps F ra rb x rest

/-- Read both representatives of a pair; on a merge relabel the class of `b`
in place, reading and writing each listed vertex once. -/
def findProgram (vs : List (Fin n)) : Program n (FindState n)
  | .pair [] _ => none
  | .pair ((a,b) :: ps) F => some ((a,none),fun ra => .second b ps F a ra)
  | .second b ps F a ra => some ((b,none),fun rb =>
      if ra = rb then .pair ps F else resume ps (insert s(a,b) F) ra rb vs)
  | .relabel ps F ra rb x rest => some ((x,none),fun v => .store ps F ra rb x rest v)
  | .store ps F ra rb x rest v =>
      some ((x,some (if v = rb then ra else v)),fun _ => resume ps F ra rb rest)

theorem relabel_run (vs : List (Fin n)) (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n)))
    (ra rb : ℕ) (hab : ra ≠ rb) (hra : ra < 2^b) (rest : List (Fin n)) :
    ∀ (x : Fin n) (t : Table n), (∀ y, t y < 2^b) →
      wordRun b (findProgram vs) (2*(rest.length+1)) (.relabel ps F ra rb x rest) t =
        (.pair ps F,fun y => if y ∈ x :: rest then (if t y = rb then ra else t y) else t y) := by
  induction rest with
  | nil =>
    intro x t ht
    let v := if t x = rb then ra else t x
    have hv : v < 2^b := by unfold v; split <;> simp_all
    rw [show 2*(([] : List (Fin n)).length+1) = 0+1+1 by simp,
      run_read _ _ _ _ x _ rfl (ht x),run_write _ _ _ _ x v _ rfl hv]
    simp only [resume,wordRun,List.mem_singleton]
    congr 1
    funext y
    by_cases hy : y = x
    · subst hy; simp [v]
    · simp [hy,Function.update_of_ne hy]
  | cons z zs ih =>
    intro x t ht
    let v := if t x = rb then ra else t x
    have hv : v < 2^b := by unfold v; split <;> simp_all
    have hv' : v ≠ rb := by unfold v; split <;> simp_all
    rw [show 2*((z :: zs).length+1) = 2*(zs.length+1)+1+1 by simp; ring,
      run_read _ _ _ _ x _ rfl (ht x),run_write _ _ _ _ x v _ rfl hv]
    simp only [resume]
    rw [ih z (Function.update t x v) (by
      intro y
      by_cases hy : y = x
      · subst hy; simpa using hv
      · simpa [Function.update_of_ne hy] using ht y)]
    congr 1
    funext y
    by_cases hy : y = x
    · subst hy
      by_cases hm : y ∈ z :: zs <;> simp [hm,v,hv']
    · simp [hy,Function.update_of_ne hy]

/-- Quick-find Kruskal matches `kruskal` on the forest and on the final
representative table, coded as `rep y + 1`. -/
theorem find_run {vs : List (Fin n)} (all : ∀ x, x ∈ vs) (ps : List (Fin n × Fin n)) :
    ∀ (F : Finset (Sym2 (Fin n))) (rep : Fin n → Fin n) (t : Table n),
      (∀ y, t y = (rep y).val+1) → ∀ k, ps.length*(2+2*vs.length) ≤ k →
      wordRun (labelWidth n) (findProgram vs) k (.pair ps F) t =
        (.pair [] (kruskal ps F rep).1,fun y => ((kruskal ps F rep).2 y).val+1) := by
  have fits (u : Fin n) : u.val+1 < 2^labelWidth n := code_lt (some u)
  induction ps with
  | nil =>
    intro F rep t codes k _
    rw [wordRun_stop _ _ _ rfl]
    simp only [kruskal]
    congr 1
    funext y
    exact codes y
  | cons q ps ih =>
    obtain ⟨a,b⟩ := q
    intro F rep t codes k hk
    obtain ⟨k1,rfl⟩ : ∃ k1, k = k1+1+1 := ⟨k-2,by
      have : 2 ≤ k := le_trans (by rw [List.length_cons]; nlinarith) hk
      omega⟩
    have ha := codes a
    have hb := codes b
    rw [run_read _ _ _ _ a _ rfl (by rw [ha]; exact fits _),
      run_read _ _ _ _ b _ rfl (by rw [hb]; exact fits _)]
    have same : (t a = t b) ↔ rep a = rep b := by
      rw [ha,hb,Nat.add_right_cancel_iff,Fin.val_inj]
    simp only [kruskal]
    by_cases e : rep a = rep b
    · rw [if_pos (same.mpr e),if_pos e]
      exact ih F rep t codes k1 (by rw [List.length_cons] at hk; nlinarith)
    · rw [if_neg (fun h => e (same.mp h)),if_neg e]
      obtain ⟨x0,rest,hvs⟩ : ∃ x0 rest, vs = x0 :: rest := by
        cases vs with
        | nil => exact absurd (all a) (by simp)
        | cons x0 rest => exact ⟨x0,rest,rfl⟩
      have hlen : vs.length = rest.length+1 := by rw [hvs,List.length_cons]
      obtain ⟨k2,rfl⟩ : ∃ k2, k1 = 2*(rest.length+1)+k2 := ⟨k1-2*(rest.length+1),by
        rw [List.length_cons,hlen] at hk
        have : 2*(rest.length+1) ≤ k1 := by nlinarith
        omega⟩
      have hab : t a ≠ t b := fun h => e (same.mp h)
      rw [hvs]
      simp only [resume]
      rw [wordRun_add,relabel_run (x0 :: rest) ps _ (t a) (t b) hab
        (by rw [ha]; exact fits _) rest x0 t (fun y => by rw [codes y]; exact fits _)]
      rw [← hvs]
      apply ih (insert s(a,b) F) (mergeRep rep a b)
      · intro y
        simp only [all y,if_true,codes y,mergeRep,ha,hb,Nat.add_right_cancel_iff,Fin.val_inj]
        split <;> rfl
      · rw [List.length_cons,hlen] at hk
        nlinarith

/-- Load the identity table, then run quick-find Kruskal, both through
`compile` and `simulate` on a blank flat log. -/
theorem kruskal_tape {vs : List (Fin n)} (all : ∀ x, x ∈ vs) (ps : List (Fin n × Fin n)) :
    let b := labelWidth n
    let w := (n*b).size
    let k := ps.length*(2+2*vs.length)
    let st := simulate (compile (w := w) 0 b (storeLabels (fun x : Fin n => some x))) (n*b)
      (.idle (List.finRange n)) []
    let kr := simulate (compile (w := w) 0 b (findProgram vs)) (k*b) (.idle (.pair ps ∅)) st.1.2
    kr.1.1 = .idle (.pair [] (kruskal ps ∅ id).1) ∧
      (∃ m : Image w, Holds m kr.1.2 ∧ Lays 0 b m (fun y => ((kruskal ps ∅ id).2 y).val+1)) ∧
      (kruskal ps ∅ id).1 = (sweep vs ps ∅ id).1 ∧
      st.2 ≤ History.fee w (n*b) ∧ kr.2 ≤ k*b*(n*b*(w+1)+k*b*(w+1)+w+3)+1 := by
  intro b w k st kr
  have hb := labelWidth_pos n
  have fit : 0 + n*b ≤ 2^w := by rw [zero_add]; exact (Nat.lt_size_self (n*b)).le
  have len : (List.finRange n).length = n := List.length_finRange
  obtain ⟨_,⟨m1,ok1,lay1⟩,l1,c1⟩ := compile_simulate (w := w) fit hb
    (storeLabels (fun x : Fin n => some x)) n (List.finRange n) (fun _ => 0) History.blank
    (blank_lays 0 b) (limit := n*b*(w+1)) (by simp)
  set T := (wordRun b (storeLabels (fun x : Fin n => some x)) n (List.finRange n) (fun _ => 0)).2
    with hT
  have codes : ∀ y, T y = (id y : Fin n).val+1 := by
    intro y
    have := store_run b (fun x : Fin n => some x) (List.finRange n) (fun _ => 0) y
    rw [len] at this
    rw [hT,this,if_pos (List.mem_finRange y),Nat.mod_eq_of_lt (code_lt (some y))]
    rfl
  obtain ⟨e2,⟨m2,ok2,lay2⟩,_,c2⟩ := compile_simulate (w := w) fit hb (findProgram vs) k
    (.pair ps ∅) T ok1 lay1 (limit := n*b*(w+1)+k*b*(w+1)) (Nat.add_le_add_right l1 _)
  rw [find_run all ps ∅ id T codes k le_rfl] at e2 lay2
  exact ⟨e2,⟨m2,ok2,lay2⟩,(sweep_spec all ps ∅ id).1.symm,c1,c2⟩

end QuickFind

#print axioms repSweep_spec
#print axioms repSweep_tree
#print axioms relabel_run
#print axioms find_run
#print axioms kruskal_tape
end CorrelationClustering.Astra.Exec.Bits.Words
