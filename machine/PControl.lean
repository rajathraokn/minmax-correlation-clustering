/-
Modified file. This module contains code from OpenAI's Lean library
https://github.com/openai/math (commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
directory lean/OAI/Combinatorics/KMedianRecovery/), licensed under the Apache
License 2.0; see machine/LICENSE-OpenAI-Math. The upstream code was changed for
this release: whole files or excerpts were concatenated into this module, in some
modules together with project code, and ported from Lean 4.34.1 / Mathlib d13f23b
to Lean 4.20.1 / Mathlib 5c0c94b by mechanical rewriting. machine/README.md
describes the changes, and machine/PROVENANCE.json lists the upstream files.
-/
import PScore
namespace OAI.MetricKMedianRecovery.BitMachine.BinaryOpeningActivity
open WordList
lemma optionEncode_nil_iff (o : Option (List Bool)) : Find.optionEncode o=[] ↔ o=none := by
  cases o <;> simp [Find.optionEncode]
end OAI.MetricKMedianRecovery.BitMachine.BinaryOpeningActivity

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic

def flagWords (bs : List Bool) := WordList.encode (bs.map fun b => [b])

noncomputable def flagTest (x : List Bool) :=
  (WordList.Lookup.run (pairBits (discardPrefix x,extractPrefix x))).head?.getD false

noncomputable def flagTestProgram : PolyComputes (fun x => [flagTest x]) :=
  ((discardPrefix_computes.pair extractPrefix_computes).comp WordList.Lookup.run_computes).comp
    BitMachine.head_computes

theorem flag_test (bs : List Bool) (i : ℕ) :
    flagTest (pairBits (flagWords bs,i.bits)) = bs[i]?.getD false := by
  rw [flagTest,discardPrefix_pairBits,extractPrefix_pairBits,flagWords,WordList.Lookup.run_encode,
    List.getElem?_map]
  cases bs[i]? <;> rfl

noncomputable def selectVertices (x : List Bool) :=
  WordList.filterWith flagTest (pairBits (x,WordList.Indices.run x))

noncomputable def selectProgram : PolyComputes selectVertices := by
  have p := (id_computes.pair WordList.Indices.run_computes).comp
    (WordList.filterWith_computes flagTestProgram)
  unfold selectVertices
  simpa only [Function.comp_def,id_eq] using p

theorem select_vertices (bs : List Bool) :
    selectVertices (flagWords bs) = addrWords (flagPoints bs) := by
  have e : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [selectVertices,e,addrWords,WordList.filterWith_encode,List.filter_map]
  simp only [Function.comp_def,flag_test,flagPoints,addrWords]

noncomputable def trialCount (x : List Bool) :=
  extractPrefix (BinaryDivision.divide (pairBits
    (WordList.lengthBits (discardPrefix x),extractPrefix x)))

noncomputable def trialCountProgram : PolyComputes trialCount := by
  have z := discardPrefix_computes.comp WordList.lengthBits_computes
  have p := ((z.pair extractPrefix_computes).comp BinaryDivision.divide_computes).comp
    extractPrefix_computes
  unfold trialCount
  simpa only [Function.comp_def] using p

theorem trial_count (K a : ℕ) :
    trialCount (pairBits (K.bits,trialList a)) = (a/K).bits := by
  simp only [trialCount,extractPrefix_pairBits,discardPrefix_pairBits,trialList,
    WordList.lengthBits_encode,List.length_replicate,BinaryDivision.divide_pair,value_bits]

def beforeCount (x : List Bool) :=
  decide (value (discardPrefix x)+1 ≤ value (extractPrefix x))

noncomputable def beforeProgram : PolyComputes (fun x => [beforeCount x]) := by
  have p := NatOps.le (NatOps.add discardPrefix_computes (const_computes (1:ℕ).bits))
    extractPrefix_computes
  unfold beforeCount
  simpa only [value_bits] using p

theorem before_count (m i : ℕ) :
    beforeCount (pairBits (m.bits,i.bits)) = decide (i < m) := by
  simp only [beforeCount,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,Nat.succ_le_iff]

theorem prefix_range (m a : ℕ) (h : m ≤ a) :
    ((List.range a).filter fun i => decide (i < m)) = List.range m := by
  induction a, h using Nat.le_induction with
  | base => exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  | succ a h ih =>
    rw [List.range_succ,List.filter_append,ih]
    simp [Nat.not_lt.mpr h]

noncomputable def limitTrials (x : List Bool) :=
  let ids := WordList.Indices.run (discardPrefix x)
  let kept := WordList.filterWith beforeCount (pairBits (trialCount x,ids))
  WordList.mapWith (fun _ => []) (pairBits ([],kept))

noncomputable def limitProgram : PolyComputes limitTrials := by
  have ids := discardPrefix_computes.comp WordList.Indices.run_computes
  have kept := (trialCountProgram.pair ids).comp (WordList.filterWith_computes beforeProgram)
  have p := ((const_computes []).pair kept).comp (WordList.mapWith_computes (const_computes []))
  unfold limitTrials
  simpa only [Function.comp_def] using p

theorem limit_trials (K a : ℕ) :
    limitTrials (pairBits (K.bits,trialList a)) = trialList (a/K) := by
  have e : WordList.Indices.run (trialList a) = addrWords (List.range a) := by
    rw [trialList,WordList.Indices.run_encode,List.length_replicate,addrWords]
  rw [limitTrials]
  rw [discardPrefix_pairBits,e,trial_count,addrWords,WordList.filterWith_encode,List.filter_map]
  simp only [Function.comp_def,before_count,prefix_range _ _ (Nat.div_le_self a K),
    WordList.mapWith_encode,List.map_map,List.map_const',List.length_range,trialList]

def fourCopies (x : List Bool) := (x++x)++(x++x)

noncomputable def copiesProgram : PolyComputes fourCopies :=
  (id_computes.append id_computes).append (id_computes.append id_computes)

theorem four_copies (Z : ℕ) : fourCopies (trialList Z) = trialList (4*Z) := by
  have h (x y : ℕ) : trialList x ++ trialList y = trialList (x+y) := by
    rw [trialList,trialList,trialList,← WordList.encode_append,List.replicate_add]
  rw [fourCopies,h,h,show Z+Z+(Z+Z) = 4*Z by omega]

def flagRequest (k K Z : ℕ) (bs w : List Bool) :=
  pairBits (k.bits,pairBits (K.bits,pairBits (trialList Z,pairBits (flagWords bs,w))))

noncomputable def flagsToVertices (x : List Bool) :=
  let y := discardPrefix x
  let z := discardPrefix y
  let data := discardPrefix z
  let Z := extractPrefix z
  let bs := extractPrefix data
  let m := limitTrials (pairBits (extractPrefix y,fourCopies Z))
  let u := (128*value (WordList.lengthBits Z)).bits
  let pts := pairBits (WordList.lengthBits bs,selectVertices bs)
  pairBits (extractPrefix x,pairBits (pairBits (m,u),pairBits (pts,discardPrefix data)))

noncomputable def flagsProgram : PolyComputes flagsToVertices := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := b.comp b
  have data := z.comp b
  have Z := z.comp a
  have bs := data.comp a
  have m := ((b.comp a).pair (Z.comp copiesProgram)).comp limitProgram
  have u := NatOps.mul (const_computes (128:ℕ).bits) (Z.comp WordList.lengthBits_computes)
  have pts := (bs.comp WordList.lengthBits_computes).pair (bs.comp selectProgram)
  have p := a.pair ((m.pair u).pair (pts.pair (data.comp b)))
  unfold flagsToVertices
  simpa only [Function.comp_def,value_bits] using p

theorem flags_vertices (k K Z : ℕ) (bs w : List Bool) :
    flagsToVertices (flagRequest k K Z bs w) =
      vertexRequest k (4*Z/K) (128*Z) bs.length (flagPoints bs) w := by
  have a : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have b : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  simp only [flagsToVertices,flagRequest,extractPrefix_pairBits,discardPrefix_pairBits,
    four_copies,limit_trials,a,b,value_bits,select_vertices,vertexRequest,vertexInput]

noncomputable def flagsRun := vertexRun ∘ flagsToVertices

noncomputable def flagsRunProgram : PolyComputes flagsRun :=
  flagsProgram.comp vertexProgram

noncomputable def flagsMachine : Turing.TapePoly id id flagsRun := onTapes flagsRunProgram

theorem flags_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    flagsRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      flagResult k K Z bs (List.ofFn v) := by
  rw [flagsRun,Function.comp_apply,flags_vertices,vertex_success,flagResult]

theorem flags_size (k K Z : ℕ) (bs w : List Bool) :
    (flagRequest k K Z bs w).length ≤ flagCap k K Z bs.length w.length := by
  have h := WordList.encode_le_bound (bs.map fun b => [b]) 1 (by
    intro w hw
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
    exact le_rfl)
  rw [List.length_map] at h
  simp only [flagRequest,flagCap,flagWords,pairBits_length,Nat.size_eq_bits_len,trial_size]
  omega

theorem flags_steps (k K Z : ℕ) (bs w : List Bool) :
    (flagsMachine.outputsFun (flagRequest k K Z bs w)).steps ≤
      flagsMachine.time.eval (flagCap k K Z bs.length w.length) := by
  apply (flagsMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact flags_size k K Z bs w

#print axioms flagPoints
#print axioms flagResult
#print axioms flagCap
#print axioms flagWords
#print axioms flagTest
#print axioms flagTestProgram
#print axioms flag_test
#print axioms selectVertices
#print axioms selectProgram
#print axioms select_vertices
#print axioms trialCount
#print axioms trialCountProgram
#print axioms trial_count
#print axioms beforeCount
#print axioms beforeProgram
#print axioms before_count
#print axioms prefix_range
#print axioms limitTrials
#print axioms limitProgram
#print axioms limit_trials
#print axioms fourCopies
#print axioms copiesProgram
#print axioms four_copies
#print axioms flagRequest
#print axioms flagsToVertices
#print axioms flagsProgram
#print axioms flags_vertices
#print axioms flagsRun
#print axioms flagsRunProgram
#print axioms flagsMachine
#print axioms flags_success
#print axioms flags_size
#print axioms flags_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device


namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open BinaryPhaseFirst

theorem contains_addr (i : ℕ) (js : List ℕ) :
    BinaryPhaseFirst.contains (pairBits (i.bits,addrWords js)) = decide (i ∈ js) := by
  simp only [BinaryPhaseFirst.contains,addrWords,WordList.Find.run_encode]
  apply decide_eq_decide.mpr
  simp only [ne_eq,BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,natEq,
    extractPrefix_pairBits,discardPrefix_pairBits,value_bits,decide_eq_true_eq]
  simp

def pivotPacked (p : PivotData) := pairBits (addrWords p.1,addrWords p.2)
def pivotWords (ps : List PivotData) := WordList.encode (ps.map pivotPacked)

noncomputable def termData (x : List Bool) :=
  let c := extractPrefix x
  let b := extractPrefix (discardPrefix x)
  let o := discardPrefix (discardPrefix x)
  let a := if BinaryPhaseFirst.contains (pairBits (c,b)) then (1:ℕ).bits else (0:ℕ).bits
  let d := if BinaryPhaseFirst.contains (pairBits (c,o)) then WordList.lengthBits b else (0:ℕ).bits
  let den := WordList.lengthBits o
  let frac := if decide (value den = 0) then pairBits ((0:ℕ).bits,(1:ℕ).bits) else pairBits (d,den)
  pairBits (a,frac)

noncomputable def termDataProgram : PolyComputes termData := by
  have c := extractPrefix_computes
  have r := discardPrefix_computes
  have b := r.comp c
  have o := r.comp r
  have z := const_computes (0:ℕ).bits
  have a := ((c.pair b).comp contains_computes).cond (const_computes (1:ℕ).bits) z
  have d := ((c.pair o).comp contains_computes).cond (b.comp WordList.lengthBits_computes) z
  have den := o.comp WordList.lengthBits_computes
  have p := a.pair ((den.comp BinaryDivision.zeroTest_computes).cond
    (const_computes (pairBits ((0:ℕ).bits,(1:ℕ).bits))) (d.pair den))
  unfold termData
  simpa only [Function.comp_def] using p

theorem term_data (c : ℕ) (p : PivotData) :
    termData (pairBits (c.bits,pivotPacked p)) = scorePack (pivotTerm c p) := by
  simp only [termData,pivotPacked,extractPrefix_pairBits,discardPrefix_pairBits,addrWords,
    WordList.lengthBits_encode,List.length_map,value_bits,decide_eq_true_eq,pivotTerm,maskFrac,
    score_pair]
  have h (xs : List ℕ) := contains_addr c xs
  unfold addrWords at h
  simp only [h,decide_eq_true_eq]
  split_ifs <;> rfl

noncomputable def pivotAcc (x : List Bool) :=
  scoreRun (WordList.Fold.pack (WordList.reverse (WordList.mapWith termData x)) [] (scorePack scoreSeed))

noncomputable def accProgram : PolyComputes pivotAcc := by
  have ws := (WordList.mapWith_computes termDataProgram).comp WordList.reverse_computes
  have p := (WordList.Fold.pack_computes ws (const_computes [])
    (const_computes (scorePack scoreSeed))).comp scoreProgram
  unfold pivotAcc
  simpa only [Function.comp_def] using p

theorem pivot_acc (c : ℕ) (ps : List PivotData) :
    pivotAcc (pairBits (c.bits,pivotWords ps)) = scorePack (scoreFold (ps.reverse.map (pivotTerm c))) := by
  rw [← score_run]
  simp only [pivotAcc,pivotWords,WordList.mapWith_encode,WordList.reverse_encode,
    scoreInput,List.map_map,Function.comp_def,term_data,List.map_reverse]

noncomputable def voteBit (x : List Bool) :=
  let y := pivotAcc (pairBits (discardPrefix x,extractPrefix x))
  decide (value (extractPrefix y) ≤ value (extractPrefix (discardPrefix y)))

noncomputable def voteProgram : PolyComputes (fun x => [voteBit x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have s := (b.pair a).comp accProgram
  have p := NatOps.le (s.comp a) ((s.comp b).comp a)
  unfold voteBit
  simpa only [Function.comp_def] using p

theorem vote_bit (ps : List PivotData) (c : ℕ) :
    voteBit (pairBits (pivotWords ps,c.bits)) = pivotVote ps c := by
  simp only [voteBit,extractPrefix_pairBits,discardPrefix_pairBits,pivot_acc,score_pair,value_bits,pivotVote]

noncomputable def eligible (x : List Bool) := WordList.filterWith voteBit x

noncomputable def eligibleProgram : PolyComputes eligible :=
  WordList.filterWith_computes voteProgram

theorem eligible_eq (ps : List PivotData) (cs : List ℕ) :
    eligible (pairBits (pivotWords ps,addrWords cs)) =
      addrWords (cs.filter (pivotVote ps)) := by
  simp only [eligible,addrWords,WordList.filterWith_encode,List.filter_map,Function.comp_def,vote_bit]

noncomputable def pivotMiss (x : List Bool) :=
  !BinaryPhaseFirst.contains (pairBits (extractPrefix x,discardPrefix (discardPrefix x)))

noncomputable def missProgram : PolyComputes (fun x => [pivotMiss x]) := by
  have b := discardPrefix_computes
  have h := (extractPrefix_computes.pair (b.comp b)).comp contains_computes
  have p := h.cond (const_computes [false]) (const_computes [true])
  convert p using 1
  funext x
  unfold pivotMiss
  simp only [Function.comp_def]
  have e (b : Bool) : [!b] = (if b then [false] else [true]) := by cases b <;> rfl
  exact e _

noncomputable def notEqualProgram : PolyComputes (fun x => [!natEq x]) := by
  have p := natEq_computes.cond (const_computes [false]) (const_computes [true])
  convert p using 1
  funext x
  cases natEq x <;> rfl

theorem pivot_miss (c : ℕ) (ps : List PivotData) :
    WordList.filterWith pivotMiss (pairBits (c.bits,pivotWords ps)) =
      pivotWords (ps.filter (fun p => decide (c ∉ p.2))) := by
  simp only [WordList.filterWith_encode,pivotWords,List.filter_map,Function.comp_def,
    pivotMiss,pivotPacked,extractPrefix_pairBits,discardPrefix_pairBits,contains_addr,decide_not]

theorem pivot_drop (c : ℕ) (cs : List ℕ) :
    WordList.filterWith (fun x => !natEq x) (pairBits (c.bits,addrWords cs)) =
      addrWords (cs.filter fun i => i != c) := by
  simp only [WordList.filterWith_encode,addrWords,List.filter_map,Function.comp_def,
    natEq,extractPrefix_pairBits,discardPrefix_pairBits,value_bits]
  have h : (fun i : ℕ => !decide (c = i)) = (fun i => i != c) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,bne_iff_ne]
    exact not_congr eq_comm
  rw [h]

def pivotPack (s : PivotState) :=
  pairBits (addrWords s.1,pairBits (addrWords s.2.1,pivotWords s.2.2))

noncomputable def chooseWord (x : List Bool) :=
  eligible (pairBits (discardPrefix (discardPrefix x),extractPrefix (discardPrefix x)))

noncomputable def chooseProgram : PolyComputes chooseWord := by
  have b := discardPrefix_computes
  have p := ((b.comp b).pair (b.comp extractPrefix_computes)).comp eligibleProgram
  unfold chooseWord
  simpa only [Function.comp_def] using p

noncomputable def pivotStep (x : List Bool) :=
  let w := chooseWord x
  let c := WordList.head w
  let cs := extractPrefix (discardPrefix x)
  let ps := discardPrefix (discardPrefix x)
  if decide (w = []) then x else
    pairBits (extractPrefix x ++ WordList.cons c [],
      pairBits (WordList.filterWith (fun t => !natEq t) (pairBits (c,cs)),
        WordList.filterWith pivotMiss (pairBits (c,ps))))

noncomputable def stepProgram : PolyComputes pivotStep := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := chooseProgram.comp WordList.head_computes
  have picked := a.append (WordList.cons_computes c (const_computes []))
  have rest := (c.pair (b.comp a)).comp (WordList.filterWith_computes notEqualProgram)
  have rows := (c.pair (b.comp b)).comp (WordList.filterWith_computes missProgram)
  have p := (chooseProgram.comp isEmpty_computes).cond id_computes (picked.pair (rest.pair rows))
  unfold pivotStep
  simpa only [Function.comp_def,id_eq] using p

theorem addr_append (xs ys : List ℕ) :
    addrWords (xs ++ ys) = addrWords xs ++ addrWords ys := by
  rw [addrWords,List.map_append,WordList.encode_append]
  rfl

theorem eligible_head (ps : List PivotData) (cs : List ℕ) :
    cs.find? (pivotVote ps) = (cs.filter (pivotVote ps)).head? := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : pivotVote ps c <;> simp only [List.find?_cons,List.filter_cons,h,Bool.false_eq_true,
      ite_true,ite_false,List.head?_cons,ih]

theorem pivot_step (s : PivotState) : pivotStep (pivotPack s) = pivotPack (pivotMove s) := by
  rcases s with ⟨ds,cs,ps⟩
  have h : chooseWord (pivotPack (ds,cs,ps)) = addrWords (cs.filter (pivotVote ps)) := by
    simp only [chooseWord,pivotPack,extractPrefix_pairBits,discardPrefix_pairBits,eligible_eq]
  simp only [pivotStep,h,pivotMove,eligible_head]
  cases e : cs.filter (pivotVote ps) with
  | nil => rfl
  | cons c cs' =>
    have g : addrWords (c::cs') = WordList.cons c.bits (addrWords cs') := rfl
    simp only [g,WordList.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,List.head?_cons,
      WordList.head_cons,pivotPack,extractPrefix_pairBits,discardPrefix_pairBits,
      pivot_miss,pivot_drop,addr_append]
    rfl

theorem pivot_filter_size {α : Type} (f : α → List Bool) (p : α → Bool) (xs : List α) :
    (WordList.encode ((xs.filter p).map f)).length ≤ (WordList.encode (xs.map f)).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_true,ite_false,List.map_cons,
        WordList.encode,WordList.length_cons] <;> omega

theorem pivot_erase_size (c : ℕ) (cs : List ℕ) (h : c ∈ cs) :
    (addrWords [c]).length + (addrWords (cs.filter fun i => i != c)).length ≤
      (addrWords cs).length := by
  induction cs with
  | nil => simp at h
  | cons x xs ih =>
    have e (y : ℕ) (ys : List ℕ) : (addrWords (y::ys)).length =
        (addrWords [y]).length + (addrWords ys).length := by
      exact congrArg List.length (addr_append [y] ys) |>.trans List.length_append
    rw [e x xs]
    by_cases hx : x = c
    · subst x
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false]
      exact Nat.add_le_add_left (pivot_filter_size Nat.bits _ xs) _
    · have h' := ih ((List.mem_cons.mp h).resolve_left (Ne.symm hx))
      rw [List.filter_cons,if_pos (bne_iff_ne.mpr hx),e x _]
      omega

theorem pivot_move_size (s : PivotState) :
    (pivotPack (pivotMove s)).length ≤ (pivotPack s).length := by
  rcases s with ⟨ds,cs,ps⟩
  simp only [pivotMove]
  cases e : cs.find? (pivotVote ps) with
  | none => exact le_rfl
  | some c =>
    have a := pivot_erase_size c cs (List.mem_of_find?_eq_some e)
    have b : (pivotWords (ps.filter fun p => decide (c ∉ p.2))).length ≤
        (pivotWords ps).length := pivot_filter_size pivotPacked _ _
    simp only [pivotPack,pairBits_length,addr_append,List.length_append]
    omega

theorem pivot_cycle_size (s : PivotState) (k : ℕ) :
    (pivotPack (pivotCycle k s)).length ≤ (pivotPack s).length := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pivotCycle,List.replicate_succ,List.foldl_cons]
    exact (ih _).trans (pivot_move_size s)

noncomputable def pivotOp := pivotStep ∘ WordList.Fold.accum

noncomputable def pivotOpProgram : PolyComputes pivotOp :=
  WordList.Fold.accum_computes.comp stepProgram

theorem pivot_eval (ws : List (List Bool)) (s : PivotState) :
    ws.foldl (WordList.Fold.operation pivotOp []) (pivotPack s) =
      pivotPack (pivotCycle ws.length s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have e : WordList.Fold.operation pivotOp [] (pivotPack s) w = pivotPack (pivotMove s) := by
      change pivotStep (WordList.Fold.accum (WordList.Fold.pack [] w (pivotPack s))) = _
      rw [WordList.Fold.accum_pack,pivot_step]
    rw [List.foldl_cons,e,ih,List.length_cons,pivotCycle,pivotCycle,List.replicate_succ,List.foldl_cons]

noncomputable def pivotLoop := WordList.Fold.run pivotOp Polynomial.X

noncomputable def loopProgram : PolyComputes pivotLoop :=
  WordList.Fold.run_computes pivotOpProgram Polynomial.X

theorem pivot_loop (ws : List (List Bool)) (s : PivotState) :
    pivotLoop (WordList.Fold.pack (WordList.encode ws) [] (pivotPack s)) =
      pivotPack (pivotCycle ws.length s) := by
  rw [pivotLoop,WordList.Fold.run_encode _ _ _ _ _ (pivotPack s).length]
  · exact pivot_eval ws s
  · intro i
    rw [pivot_eval]
    exact pivot_cycle_size _ _
  · rw [Polynomial.eval_X,WordList.Fold.length_pack]

def pivotInput (cs : List ℕ) (ps : List PivotData) := pairBits (addrWords cs,pivotWords ps)

def pivotSeed (x : List Bool) :=
  WordList.Fold.pack (extractPrefix x) [] (pairBits ([],x))

noncomputable def seedProgram : PolyComputes pivotSeed :=
  WordList.Fold.pack_computes extractPrefix_computes (const_computes [])
    ((const_computes []).pair id_computes)

def orderOut (x : List Bool) := extractPrefix x ++ extractPrefix (discardPrefix x)

noncomputable def outProgram : PolyComputes orderOut :=
  extractPrefix_computes.append (discardPrefix_computes.comp extractPrefix_computes)

theorem order_out (s : PivotState) : orderOut (pivotPack s) = addrWords (pivotFinish s) := by
  simp only [orderOut,pivotPack,extractPrefix_pairBits,discardPrefix_pairBits,pivotFinish,addr_append]

noncomputable def orderRun := orderOut ∘ pivotLoop ∘ pivotSeed

noncomputable def orderProgram : PolyComputes orderRun :=
  seedProgram.comp (loopProgram.comp outProgram)

noncomputable def orderMachine : Turing.TapePoly id id orderRun := onTapes orderProgram

theorem order_run (cs : List ℕ) (ps : List PivotData) :
    orderRun (pivotInput cs ps) = addrWords (pivotOrder cs ps) := by
  have e : pivotSeed (pivotInput cs ps) =
      WordList.Fold.pack (WordList.encode (cs.map Nat.bits)) [] (pivotPack ([],cs,ps)) := by
    rw [pivotSeed,pivotInput,extractPrefix_pairBits]
    rfl
  rw [orderRun,Function.comp_apply,Function.comp_apply,e,pivot_loop,order_out,List.length_map,pivotOrder]

theorem order_steps (cs : List ℕ) (ps : List PivotData) :
    (orderMachine.outputsFun (pivotInput cs ps)).steps ≤
      orderMachine.time.eval (2*(addrWords cs).length+1+(pivotWords ps).length) := by
  apply (orderMachine.outputsFun _).steps_le_m.trans
  rw [id_eq,pivotInput,pairBits_length]

#print axioms pivotTerm
#print axioms pivotVote
#print axioms pivotMove
#print axioms pivotCycle
#print axioms pivotFinish
#print axioms pivotOrder
#print axioms contains_addr
#print axioms pivotPacked
#print axioms pivotWords
#print axioms termData
#print axioms termDataProgram
#print axioms term_data
#print axioms pivotAcc
#print axioms accProgram
#print axioms pivot_acc
#print axioms voteBit
#print axioms voteProgram
#print axioms vote_bit
#print axioms eligible
#print axioms eligibleProgram
#print axioms eligible_eq
#print axioms pivotMiss
#print axioms missProgram
#print axioms notEqualProgram
#print axioms pivot_miss
#print axioms pivot_drop
#print axioms pivotPack
#print axioms chooseWord
#print axioms chooseProgram
#print axioms pivotStep
#print axioms stepProgram
#print axioms addr_append
#print axioms eligible_head
#print axioms pivot_step
#print axioms pivot_filter_size
#print axioms pivot_erase_size
#print axioms pivot_move_size
#print axioms pivot_cycle_size
#print axioms pivotOp
#print axioms pivotOpProgram
#print axioms pivot_eval
#print axioms pivotLoop
#print axioms loopProgram
#print axioms pivot_loop
#print axioms pivotInput
#print axioms pivotSeed
#print axioms seedProgram
#print axioms orderOut
#print axioms outProgram
#print axioms order_out
#print axioms orderRun
#print axioms orderProgram
#print axioms orderMachine
#print axioms order_run
#print axioms order_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device


namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox

noncomputable def indexPass (x : List Bool) :=
  let a := WordList.Lookup.run (pairBits (discardPrefix x,extractPrefix x))
  decide (value (extractPrefix a) ≤ value (extractPrefix (discardPrefix a)))

noncomputable def passProgram : PolyComputes (fun x => [indexPass x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have s := (b.pair a).comp WordList.Lookup.run_computes
  have p := NatOps.le (s.comp a) ((s.comp b).comp a)
  unfold indexPass
  simpa only [Function.comp_def] using p

theorem index_pass (ss : List ScoreRow) (i : ℕ) (h : i < ss.length) :
    indexPass (pairBits (packedScores ss,i.bits)) = (ss[i]?.map scoreAccept).getD false := by
  rw [indexPass,discardPrefix_pairBits,extractPrefix_pairBits,← packed_scores,
    WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem h]
  simp only [Option.map_some,Option.getD_some,score_pair,extractPrefix_pairBits,
    discardPrefix_pairBits,value_bits,scoreAccept]

noncomputable def passIndices (x : List Bool) :=
  WordList.filterWith indexPass (pairBits (x,WordList.Indices.run x))

noncomputable def passIndicesProgram : PolyComputes passIndices := by
  have p := (id_computes.pair WordList.Indices.run_computes).comp (WordList.filterWith_computes passProgram)
  unfold passIndices
  simpa only [Function.comp_def,id_eq] using p

def successes (ss : List ScoreRow) :=
  (List.range ss.length).filter fun i => (ss[i]?.map scoreAccept).getD false

theorem pass_indices (ss : List ScoreRow) : passIndices (packedScores ss) = addrWords (successes ss) := by
  have e : WordList.Indices.run (packedScores ss) = addrWords (List.range ss.length) := by
    rw [← packed_scores,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [passIndices,e,addrWords,WordList.filterWith_encode,List.filter_map,addrWords,successes]
  apply congrArg WordList.encode
  apply congrArg (List.map Nat.bits)
  apply List.filter_congr
  intro i hi
  simp only [Function.comp_apply]
  exact index_pass ss i (List.mem_range.mp hi)

theorem success_head (ss : List ScoreRow) : firstScore ss = (successes ss).head? := by
  unfold firstScore successes
  generalize List.range ss.length = ids
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : (ss[i]?.map scoreAccept).getD false <;>
      simp only [List.find?_cons,List.filter_cons,h,Bool.false_eq_true,ite_true,ite_false,List.head?_cons,ih]

noncomputable def tickWord (x : List Bool) :=
  let ids := passIndices x
  let m := value (WordList.lengthBits x)
  if decide (ids = []) then [] else (2*(m+value (WordList.head ids))+1).bits

noncomputable def tickWordProgram : PolyComputes tickWord := by
  have s := NatOps.add WordList.lengthBits_computes (passIndicesProgram.comp WordList.head_computes)
  have d := NatOps.mul (const_computes (2:ℕ).bits) s
  have p := (passIndicesProgram.comp isEmpty_computes).cond (const_computes [])
    (NatOps.add d (const_computes (1:ℕ).bits))
  unfold tickWord
  simpa only [Function.comp_def,value_bits] using p

theorem tick_word (ss : List ScoreRow) : tickWord (packedScores ss) = (winningTick ss).bits := by
  have e : WordList.lengthBits (packedScores ss) = ss.length.bits := by
    rw [← packed_scores,WordList.lengthBits_encode,List.length_map]
  simp only [tickWord,pass_indices,e,value_bits,winningTick,success_head]
  cases successes ss with
  | nil => simp [addrWords, WordList.encode]
  | cons i ids =>
    have g : addrWords (i::ids) = WordList.cons i.bits (addrWords ids) := rfl
    simp only [g,WordList.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,List.head?_cons,
      WordList.head_cons,value_bits,Option.map_some,Option.getD_some]

def oneIndex (n x : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (n.bits,x.bits),RationalArray.encode xs)

noncomputable def distAt (x : List Bool) :=
  let v := extractPrefix x
  let address := squareCell (pairBits (extractPrefix v,discardPrefix x))
  distCell (pairBits (discardPrefix v,address))

noncomputable def atProgram : PolyComputes distAt := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := ((a.comp a).pair b).comp indexProgram
  have p := ((a.comp b).pair z).comp distCellProgram
  unfold distAt
  simpa only [Function.comp_def] using p

theorem dist_at (n x y : ℕ) (xs : List ℚ) :
    distAt (pairBits (oneIndex n x xs,y.bits)) =
      BinaryRational.encode (xs[squareIndex n y x]?.getD 0) := by
  simp only [distAt,oneIndex,squareCell,extractPrefix_pairBits,discardPrefix_pairBits,
    value_bits,dist_cell]

def rationalLE (x : List Bool) :=
  decide (BinaryRational.decode (discardPrefix x) ≤ BinaryRational.decode (extractPrefix x))

noncomputable def rationalLEProgram : PolyComputes (fun x => [rationalLE x]) :=
  RatOps.le (RatOps.ofWords discardPrefix_computes) (RatOps.ofWords extractPrefix_computes)

noncomputable def nearBit (x : List Bool) :=
  rationalLE (pairBits (extractPrefix (extractPrefix x),
    distAt (pairBits (discardPrefix (extractPrefix x),discardPrefix x))))

noncomputable def nearProgram : PolyComputes (fun x => [nearBit x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := ((a.comp b).pair b).comp atProgram
  have p := ((a.comp a).pair d).comp rationalLEProgram
  unfold nearBit
  simpa only [Function.comp_def] using p

noncomputable def farProgram : PolyComputes (fun x => [!nearBit x]) := by
  have p := nearProgram.cond (const_computes [false]) (const_computes [true])
  convert p using 1
  funext x
  cases nearBit x <;> rfl

theorem near_bit (q : ℚ) (n x y : ℕ) (xs : List ℚ) :
    nearBit (pairBits (pairBits (BinaryRational.encode q,oneIndex n x xs),y.bits)) =
      decide (xs[squareIndex n y x]?.getD 0 ≤ q) := by
  simp only [nearBit,rationalLE,extractPrefix_pairBits,discardPrefix_pairBits,dist_at,BinaryRational.decode_encode]

def boundPair (j u : ℕ) :=
  pairBits (BinaryRational.encode (((j : ℚ)-1)/u),BinaryRational.encode (((j : ℚ)+1)/u))

noncomputable def calcBounds (x : List Bool) :=
  boundPair (value (extractPrefix x)) (value (discardPrefix x))

noncomputable def boundsProgram : PolyComputes calcBounds := by
  have j := RatOps.nat extractPrefix_computes
  have u := RatOps.nat discardPrefix_computes
  have p := (RatOps.div (RatOps.sub j (RatOps.const 1)) u).pair
    (RatOps.div (RatOps.add j (RatOps.const 1)) u)
  unfold calcBounds boundPair
  exact p

def rangeContext (n j u : ℕ) (pts : List ℕ) (xs : List ℚ) :=
  pairBits (boundPair j u,pairBits (vertexInput n pts,RationalArray.encode xs))

noncomputable def windowCell (x : List Bool) :=
  let c := extractPrefix x
  let b := extractPrefix c
  let z := discardPrefix c
  let v := extractPrefix z
  let a := pairBits (pairBits (extractPrefix v,discardPrefix x),discardPrefix z)
  let outer := WordList.filterWith nearBit (pairBits (pairBits (discardPrefix b,a),discardPrefix v))
  let bad := WordList.filterWith (fun t => !nearBit t) (pairBits (pairBits (extractPrefix b,a),outer))
  pairBits (bad,outer)

noncomputable def windowCellProgram : PolyComputes windowCell := by
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have b := l.comp l
  have z := l.comp r
  have v := z.comp l
  have a := ((v.comp l).pair r).pair (z.comp r)
  have o := (((b.comp r).pair a).pair (v.comp r)).comp (WordList.filterWith_computes nearProgram)
  have bad := (((b.comp l).pair a).pair o).comp (WordList.filterWith_computes farProgram)
  have p := bad.pair o
  unfold windowCell
  simpa only [Function.comp_def] using p

theorem window_cell (n j u x : ℕ) (pts : List ℕ) (xs : List ℚ) :
    let d := fun y => xs[squareIndex n y x]?.getD 0
    let outer := pts.filter fun y => decide (d y ≤ ((j : ℚ)+1)/u)
    windowCell (pairBits (rangeContext n j u pts xs,x.bits)) =
      pivotPacked (outer.filter (fun y => !(decide (d y ≤ ((j : ℚ)-1)/u))),outer) := by
  have h (q : ℚ) (y : ℕ) := near_bit q n x y xs
  unfold oneIndex at h
  simp only [windowCell,rangeContext,boundPair,vertexInput,extractPrefix_pairBits,
    discardPrefix_pairBits,addrWords,WordList.filterWith_encode,List.filter_map,
    Function.comp_def,h,pivotPacked]

noncomputable def orderFromContext (x : List Bool) :=
  let ids := discardPrefix (extractPrefix (discardPrefix x))
  orderRun (pairBits (ids,WordList.mapWith windowCell (pairBits (x,ids))))

noncomputable def contextProgram : PolyComputes orderFromContext := by
  have b := discardPrefix_computes
  have ids := (b.comp extractPrefix_computes).comp b
  have rows := (id_computes.pair ids).comp (WordList.mapWith_computes windowCellProgram)
  have p := (ids.pair rows).comp orderProgram
  unfold orderFromContext
  simpa only [Function.comp_def,id_eq] using p

theorem context_order (n j u : ℕ) (pts : List ℕ) (xs : List ℚ) :
    orderFromContext (rangeContext n j u pts xs) =
      addrWords (pivotOrder pts (activeRows n j u pts xs)) := by
  have g : discardPrefix (extractPrefix (discardPrefix (rangeContext n j u pts xs))) =
      addrWords pts := by
    simp only [rangeContext,vertexInput,discardPrefix_pairBits,extractPrefix_pairBits]
  rw [orderFromContext,g,← order_run]
  simp only [pivotInput,pivotWords,addrWords,WordList.mapWith_encode,List.map_map,
    Function.comp_def,window_cell,activeRows]

noncomputable def vertexContext (x : List Bool) :=
  let q := discardPrefix x
  let u := discardPrefix (extractPrefix q)
  let v := discardPrefix q
  let row := (discardPrefix (extractPrefix (discardPrefix v))).tail
  let j := tickWord (vertexRun x)
  pairBits (calcBounds (pairBits (j,u)),pairBits (extractPrefix v,row))

noncomputable def vertexContextProgram : PolyComputes vertexContext := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have u := (b.comp a).comp b
  have v := b.comp b
  have row := (((v.comp b).comp a).comp b).comp WordOperations.tail_computes
  have j := vertexProgram.comp tickWordProgram
  have p := ((j.pair u).comp boundsProgram).pair ((v.comp a).pair row)
  unfold vertexContext
  simpa only [Function.comp_def] using p

theorem vertex_context (k m u n : ℕ) (pts : List ℕ) (B : ℕ) (xs : List ℚ) (t : List Bool) :
    vertexContext (vertexRequest k m u n pts (distReply B xs t)) =
      rangeContext n (winningTick (scoredRows k m u n pts xs)) u pts xs := by
  have e : vertexRun (vertexRequest k m u n pts (distReply B xs t)) =
      packedScores (scoredRows k m u n pts xs) := by
    rw [vertexRun,Function.comp_apply,expand_request,distance_run]
    rfl
  rw [vertexContext,e,tick_word]
  simp only [vertexRequest,distReply,extractPrefix_pairBits,discardPrefix_pairBits,
    List.tail_cons,calcBounds,value_bits,rangeContext]

noncomputable def centersRun := orderFromContext ∘ vertexContext ∘ flagsToVertices

noncomputable def centersProgram : PolyComputes centersRun :=
  flagsProgram.comp (vertexContextProgram.comp contextProgram)

noncomputable def centersMachine : Turing.TapePoly id id centersRun := onTapes centersProgram

theorem centers_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    centersRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      addrWords (orderedIds k K Z bs (List.ofFn v)) := by
  rw [← dist_reply,centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,
    vertex_context,context_order,orderedIds,centerList]

theorem centers_steps (k K Z : ℕ) (bs w : List Bool) :
    (centersMachine.outputsFun (flagRequest k K Z bs w)).steps ≤
      centersMachine.time.eval (flagCap k K Z bs.length w.length) := by
  apply (centersMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact flags_size k K Z bs w

#print axioms scoreAccept
#print axioms firstScore
#print axioms winningTick
#print axioms activeRows
#print axioms scoredRows
#print axioms centerList
#print axioms orderedIds
#print axioms indexPass
#print axioms passProgram
#print axioms index_pass
#print axioms passIndices
#print axioms passIndicesProgram
#print axioms successes
#print axioms pass_indices
#print axioms success_head
#print axioms tickWord
#print axioms tickWordProgram
#print axioms tick_word
#print axioms oneIndex
#print axioms distAt
#print axioms atProgram
#print axioms dist_at
#print axioms rationalLE
#print axioms rationalLEProgram
#print axioms nearBit
#print axioms nearProgram
#print axioms farProgram
#print axioms near_bit
#print axioms boundPair
#print axioms calcBounds
#print axioms boundsProgram
#print axioms rangeContext
#print axioms windowCell
#print axioms windowCellProgram
#print axioms window_cell
#print axioms orderFromContext
#print axioms contextProgram
#print axioms context_order
#print axioms vertexContext
#print axioms vertexContextProgram
#print axioms vertex_context
#print axioms centersRun
#print axioms centersProgram
#print axioms centersMachine
#print axioms centers_success
#print axioms centers_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device


namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox

theorem flat_addr (f : List Bool → List Bool) (ctx : List Bool) (ns : List ℕ)
    (g : ℕ → List ℕ) (h : ∀ i, f (pairBits (ctx,i.bits)) = addrWords (g i)) :
    WordList.flatMapWith f (pairBits (ctx,addrWords ns)) = addrWords (ns.flatMap g) := by
  rw [addrWords,WordList.flatMapWith_encode _ _ _ (fun x => (g (value x)).map Nat.bits)]
  · simp only [addrWords,List.flatMap_map,List.map_flatMap,value_bits]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    rw [value_bits,h]
    rfl

def shiftedCell (x : List Bool) := (value (squareCell x)+2).bits

noncomputable def shiftedProgram : PolyComputes shiftedCell := by
  have p := NatOps.add indexProgram (const_computes (2:ℕ).bits)
  unfold shiftedCell
  simpa only [value_bits] using p

def duplicateCell (x : List Bool) :=
  WordList.cons [] (WordList.cons (shiftedCell x) (WordList.cons (shiftedCell x) []))

noncomputable def duplicateProgram : PolyComputes duplicateCell := by
  have z := const_computes []
  exact WordList.cons_computes z (WordList.cons_computes shiftedProgram
    (WordList.cons_computes shiftedProgram z))

theorem shifted_cell (n i c : ℕ) :
    shiftedCell (pairBits (pairBits (n.bits,i.bits),c.bits)) = (squareIndex n c i+2).bits := by
  simp only [shiftedCell,squareCell,extractPrefix_pairBits,discardPrefix_pairBits,value_bits]

theorem duplicate_cell (n i c : ℕ) :
    duplicateCell (pairBits (pairBits (n.bits,i.bits),c.bits)) =
      addrWords [0,squareIndex n c i+2,squareIndex n c i+2] := by
  rw [duplicateCell,shifted_cell]
  simp [addrWords, WordList.encode]

def bodyRequest (x : List Bool) :=
  pairBits (pairBits (extractPrefix (extractPrefix x),discardPrefix x),
    discardPrefix (extractPrefix x))

noncomputable def bodyProgram : PolyComputes bodyRequest := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := ((a.comp a).pair b).pair (a.comp b)
  unfold bodyRequest
  simpa only [Function.comp_def] using p

def queryPick (x : List Bool) :=
  addrWords [0] ++ WordList.mapWith shiftedCell (bodyRequest x) ++ addrWords [0]

noncomputable def queryGate (x : List Bool) :=
  addrWords [0] ++ WordList.flatMapWith duplicateCell (bodyRequest x) ++ addrWords [1]

noncomputable def pickProgram : PolyComputes queryPick := by
  have z := const_computes (addrWords [0])
  have p := (z.append (bodyProgram.comp (WordList.mapWith_computes shiftedProgram))).append z
  unfold queryPick
  simpa only [Function.comp_def] using p

noncomputable def gateProgram : PolyComputes queryGate := by
  have z := const_computes (addrWords [0])
  have p := (z.append (bodyProgram.comp (WordList.flatMapWith_computes duplicateProgram))).append
    (const_computes (addrWords [1]))
  unfold queryGate
  simpa only [Function.comp_def] using p

theorem query_pick (n : ℕ) (cs : List ℕ) (i : ℕ) :
    queryPick (pairBits (vertexInput n cs,i.bits)) = addrWords (pickBlock n cs i) := by
  rw [queryPick,pickBlock,addr_append,addr_append]
  simp only [bodyRequest,vertexInput,extractPrefix_pairBits,discardPrefix_pairBits,addrWords,
    WordList.mapWith_encode,List.map_map,Function.comp_def,shifted_cell]

theorem adapter_query_gate (n : ℕ) (cs : List ℕ) (i : ℕ) :
    queryGate (pairBits (vertexInput n cs,i.bits)) = addrWords (gateBlock n cs i) := by
  rw [queryGate,gateBlock,addr_append,addr_append]
  simp only [bodyRequest,vertexInput,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [flat_addr _ _ _ (fun c => [0,squareIndex n c i+2,squareIndex n c i+2]) (duplicate_cell n i)]

noncomputable def slotStream (x : List Bool) :=
  let ids := discardPrefix x
  let c := extractPrefix x
  let pick := WordList.flatMapWith queryPick (pairBits (c,WordList.reverse ids))
  let gate := WordList.flatMapWith queryGate x
  (pick ++ addrWords [1]) ++ (gate ++ addrWords [1])

noncomputable def slotStreamProgram : PolyComputes slotStream := by
  have r := discardPrefix_computes.comp WordList.reverse_computes
  have p := (extractPrefix_computes.pair r).comp (WordList.flatMapWith_computes pickProgram)
  have g := WordList.flatMapWith_computes gateProgram
  have o := const_computes (addrWords [1])
  have h := (p.append o).append (g.append o)
  unfold slotStream
  simpa only [Function.comp_def] using h

theorem slot_stream (n : ℕ) (cs : List ℕ) :
    slotStream (pairBits (vertexInput n cs,addrWords (List.range n))) = addrWords (querySlots n cs) := by
  have e (xs : List ℕ) : WordList.reverse (addrWords xs) = addrWords xs.reverse := by
    rw [addrWords,WordList.reverse_encode,addrWords,List.map_reverse]
  simp only [slotStream,extractPrefix_pairBits,discardPrefix_pairBits,e,querySlots,addr_append]
  rw [flat_addr _ _ _ (pickBlock n cs) (query_pick n cs),
    flat_addr _ _ _ (gateBlock n cs) (adapter_query_gate n cs)]

noncomputable def flagData (x : List Bool) :=
  discardPrefix (discardPrefix (discardPrefix x))

noncomputable def flagDataProgram : PolyComputes flagData :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def slotsRun (x : List Bool) :=
  let v := extractPrefix (flagData x)
  let n := WordList.lengthBits v
  let ids := WordList.Indices.run v
  slotStream (pairBits (pairBits (n,centersRun x),ids))

noncomputable def slotsProgram : PolyComputes slotsRun := by
  have v := flagDataProgram.comp extractPrefix_computes
  have n := v.comp WordList.lengthBits_computes
  have ids := v.comp WordList.Indices.run_computes
  have p := ((n.pair centersProgram).pair ids).comp slotStreamProgram
  unfold slotsRun
  simpa only [Function.comp_def] using p

theorem flag_data (k K Z : ℕ) (bs w : List Bool) :
    flagData (flagRequest k K Z bs w) = pairBits (flagWords bs,w) := by
  simp only [flagData,flagRequest,discardPrefix_pairBits]

theorem slots_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    slotsRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      addrWords (querySlots bs.length (orderedIds k K Z bs (List.ofFn v))) := by
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have ids : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  simp only [slotsRun,flag_data,extractPrefix_pairBits,len,ids,centers_success]
  exact slot_stream _ _

noncomputable def queryRun (x : List Bool) :=
  let w := discardPrefix (flagData x)
  let row := (discardPrefix (extractPrefix w)).tail
  WordList.mapWith distCell (pairBits (RationalArray.encode [0,1] ++ row,slotsRun x))

noncomputable def queryProgram : PolyComputes queryRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have w := flagDataProgram.comp b
  have row := ((w.comp a).comp b).comp WordOperations.tail_computes
  have full := (const_computes (RationalArray.encode [0,1])).append row
  have p := (full.pair slotsProgram).comp (WordList.mapWith_computes distCellProgram)
  unfold queryRun
  simpa only [Function.comp_def] using p

theorem adapter_array_prefix (xs : List ℚ) :
    RationalArray.encode [0,1] ++ RationalArray.encode xs = RationalArray.encode (0::1::xs) := by
  rw [RationalArray.encode,RationalArray.encode,← WordList.encode_append]
  rfl

theorem query_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    queryRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      UnitBox.wireRow (orderedRow k K Z bs (List.ofFn v)) := by
  have e (qs : List ℚ) : RationalArray.encode qs = UnitBox.wireRow qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      change true::UnitBox.wirePair (UnitBox.wireRat q) (RationalArray.encode qs) = _
      rw [ih,UnitBox.wireRow]
  simp only [queryRun,flag_data,discardPrefix_pairBits,slots_success]
  rw [← dist_reply]
  simp only [distReply,extractPrefix_pairBits,discardPrefix_pairBits,List.tail_cons,adapter_array_prefix,
    dist_cells,orderedRow,queryRow]
  rw [e]

noncomputable def queryMachine : Turing.TapePoly id id queryRun := onTapes queryProgram

theorem query_steps (k K Z : ℕ) (bs w : List Bool) :
    (queryMachine.outputsFun (flagRequest k K Z bs w)).steps ≤
      queryMachine.time.eval (flagCap k K Z bs.length w.length) := by
  apply (queryMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact flags_size k K Z bs w

#print axioms pickBlock
#print axioms gateBlock
#print axioms querySlots
#print axioms queryRow
#print axioms orderedRow
#print axioms flat_addr
#print axioms shiftedCell
#print axioms shiftedProgram
#print axioms duplicateCell
#print axioms duplicateProgram
#print axioms shifted_cell
#print axioms duplicate_cell
#print axioms bodyRequest
#print axioms bodyProgram
#print axioms queryPick
#print axioms queryGate
#print axioms pickProgram
#print axioms gateProgram
#print axioms query_pick
#print axioms adapter_query_gate
#print axioms slotStream
#print axioms slotStreamProgram
#print axioms slot_stream
#print axioms flagData
#print axioms flagDataProgram
#print axioms slotsRun
#print axioms slotsProgram
#print axioms flag_data
#print axioms slots_success
#print axioms queryRun
#print axioms queryProgram
#print axioms adapter_array_prefix
#print axioms query_success
#print axioms queryMachine
#print axioms query_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device


namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox

noncomputable def plusOne (x : List Bool) := (value x + 1).bits

noncomputable def plusOneProgram : PolyComputes plusOne := by
  have p := NatOps.add id_computes (const_computes (1:ℕ).bits)
  unfold plusOne
  simpa only [id_eq,value_bits] using p

noncomputable def padCell (x : List Bool) :=
  let v := plusOne (discardPrefix x)
  let w := plusOne (extractPrefix x)
  let gap := RawDrop.run (pairBits (UnaryResources.lengthBits v,w))
  v ++ List.replicate gap.length false

noncomputable def padCellProgram : PolyComputes padCell := by
  have v := discardPrefix_computes.comp plusOneProgram
  have w := extractPrefix_computes.comp plusOneProgram
  have gap := ((v.comp UnaryResources.lengthBits_computes).pair w).comp RawDrop.run_computes
  have p := v.append (UnaryResources.copy_computes gap (const_computes [false]))
  unfold padCell
  simpa only [Function.comp_def,RawUnary.copies_singleton] using p

theorem pad_cell (n i : ℕ) : padCell (pairBits (n.bits,i.bits)) = paddedId n i := by
  simp only [padCell,discardPrefix_pairBits,extractPrefix_pairBits,plusOne,value_bits,
    UnaryResources.lengthBits_eq,RawDrop.run_encode,List.length_drop,paddedId]

def linkId (x : List Bool) :=
  pairBits (WordList.Fold.context x,WordList.Fold.accum x)

noncomputable def linkIdProgram : PolyComputes linkId :=
  WordList.Fold.context_computes.pair WordList.Fold.accum_computes

theorem link_one (a w : List Bool) :
    WordList.Fold.operation linkId [] a w = pairBits (w,a) := by
  change linkId (WordList.Fold.pack [] w a) = _
  rw [linkId,WordList.Fold.context_pack,WordList.Fold.accum_pack]

theorem link_bound (ws : List (List Bool)) (a : List Bool) :
    (ws.foldl (WordList.Fold.operation linkId []) a).length ≤ a.length+(WordList.encode ws).length := by
  induction ws generalizing a with
  | nil => simp [WordList.encode]
  | cons w ws ih =>
    rw [List.foldl_cons,link_one]
    apply (ih _).trans
    rw [pairBits_length,WordList.encode,WordList.length_cons]
    dsimp only
    omega

noncomputable def linkLoop := WordList.Fold.run linkId (2*Polynomial.X)

noncomputable def linkLoopProgram : PolyComputes linkLoop :=
  WordList.Fold.run_computes linkIdProgram _

theorem link_loop (ws : List (List Bool)) :
    linkLoop (WordList.Fold.pack (WordList.encode ws) [] [false]) =
      ws.foldl (WordList.Fold.operation linkId []) [false] := by
  apply WordList.Fold.run_encode _ _ _ _ _ (1+(WordList.encode ws).length)
  · intro j
    apply (link_bound _ _).trans
    have e := WordList.length_encode_append (ws.take j) (ws.drop j)
    rw [List.take_append_drop] at e
    simp only [List.length_cons,List.length_nil]
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

noncomputable def adapter_idStream (x : List Bool) :=
  linkLoop (WordList.Fold.pack (WordList.mapWith padCell x) [] [false])

noncomputable def idStreamProgram : PolyComputes adapter_idStream :=
  (WordList.Fold.pack_computes (WordList.mapWith_computes padCellProgram)
    (const_computes []) (const_computes [false])).comp linkLoopProgram

theorem id_stream (n : ℕ) (cs : List ℕ) :
    adapter_idStream (pairBits (n.bits,addrWords cs)) = streamIds n cs := by
  simp only [adapter_idStream,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,pad_cell,
    link_loop,List.foldl_map,link_one,streamIds]
  rfl

noncomputable def frameProgram {f g : List Bool → List Bool} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun x => UnitBox.wirePair (f x).reverse (g x)) :=
  (a.comp reverse_computes).pair b

noncomputable def countStreamProgram {f g : List Bool → List Bool} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun x => streamCount (f x) (g x)) :=
  frameProgram a ((const_computes [false,false,false,false]).append b)

noncomputable def headerProgram {n c z ids row : List Bool → List Bool}
    (N : PolyComputes n) (C : PolyComputes c) (Z : PolyComputes z)
    (I : PolyComputes ids) (R : PolyComputes row) :
    PolyComputes (fun x =>
      let counts := streamCount (List.replicate 7 false ++ z x) (streamCount (n x) [])
      let tally := streamCount (n x) (streamCount (c x) [])
      let rest := UnitBox.wirePair counts.reverse [false] ++ UnitBox.wirePair (ids x).reverse []
      UnitBox.wirePair tally.reverse (row x ++ false::rest)) := by
  have e := const_computes []
  have f := const_computes [false]
  have counts := countStreamProgram ((const_computes (List.replicate 7 false)).append Z)
    (countStreamProgram N e)
  have tally := countStreamProgram N (countStreamProgram C e)
  have rest := (frameProgram counts f).append (frameProgram I e)
  exact frameProgram tally (R.append (f.append rest))

def useHeader (n c z ids row : List Bool → List Bool) (x : List Bool) :=
  let counts := streamCount (List.replicate 7 false ++ z x) (streamCount (n x) [])
  let tally := streamCount (n x) (streamCount (c x) [])
  let rest := UnitBox.wirePair counts.reverse [false] ++ UnitBox.wirePair (ids x).reverse []
  UnitBox.wirePair tally.reverse (row x ++ false::rest)

noncomputable def useProgram {n c z ids row : List Bool → List Bool}
    (N : PolyComputes n) (C : PolyComputes c) (Z : PolyComputes z)
    (I : PolyComputes ids) (R : PolyComputes row) :
    PolyComputes (useHeader n c z ids row) := headerProgram N C Z I R

noncomputable def maskLength := WordList.lengthBits ∘ (extractPrefix ∘ flagData)

noncomputable def maskLengthProgram : PolyComputes maskLength :=
  (flagDataProgram.comp extractPrefix_computes).comp WordList.lengthBits_computes

noncomputable def centerLength := WordList.lengthBits ∘ centersRun

noncomputable def centerLengthProgram : PolyComputes centerLength :=
  centersProgram.comp WordList.lengthBits_computes

noncomputable def firstLength :=
  WordList.lengthBits ∘ (extractPrefix ∘ (discardPrefix ∘ discardPrefix))

noncomputable def firstLengthProgram : PolyComputes firstLength :=
  ((discardPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes).comp
    WordList.lengthBits_computes

noncomputable def centerStream := adapter_idStream ∘ (fun x => pairBits (maskLength x,centersRun x))

noncomputable def centerStreamProgram : PolyComputes centerStream :=
  (maskLengthProgram.pair centersProgram).comp idStreamProgram

noncomputable def headerRun :=
  useHeader maskLength centerLength firstLength centerStream queryRun

noncomputable def headerRunProgram : PolyComputes headerRun :=
  @useProgram maskLength centerLength firstLength centerStream queryRun
    maskLengthProgram centerLengthProgram firstLengthProgram centerStreamProgram queryProgram

theorem header_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    headerRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      headerResult k K Z bs (List.ofFn v) := by
  have z (w : List Bool) :
      WordList.lengthBits (extractPrefix (discardPrefix (discardPrefix (flagRequest k K Z bs w)))) =
        Z.bits := by
    simp only [flagRequest,discardPrefix_pairBits,extractPrefix_pairBits,trialList,
      WordList.lengthBits_encode,List.length_replicate]
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have cnt (cs : List ℕ) : WordList.lengthBits (addrWords cs) = cs.length.bits := by
    rw [addrWords,WordList.lengthBits_encode,List.length_map]
  simp only [headerRun,useHeader,centerStream,maskLength,centerLength,firstLength,Function.comp_apply,
    z,flag_data,extractPrefix_pairBits,len,centers_success,cnt,id_stream,
    query_success,headerResult,streamHeader]

noncomputable def controllerRun (x : List Bool) :=
  pairBits (headerRun x,flagsRun x ++ [false,false,false,false])

noncomputable def controllerProgram : PolyComputes controllerRun :=
  headerRunProgram.pair (flagsRunProgram.append (const_computes [false,false,false,false]))

theorem controller_success {d : ℕ} (k K Z : ℕ) (bs : List Bool) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    controllerRun (flagRequest k K Z bs (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      controllerWord k K Z bs (List.ofFn v) := by
  rw [controllerRun,header_success,flags_success]
  rfl

noncomputable def controllerMachine : Turing.TapePoly id id controllerRun :=
  onTapes controllerProgram

theorem controller_steps (k K Z : ℕ) (bs w : List Bool) :
    (controllerMachine.outputsFun (flagRequest k K Z bs w)).steps ≤
      controllerMachine.time.eval (flagCap k K Z bs.length w.length) := by
  apply (controllerMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact flags_size k K Z bs w


noncomputable def repeatCell :=
  WordList.mapWith extractPrefix ∘ (fun x => pairBits (discardPrefix x,extractPrefix x))

noncomputable def repeatCellProgram : PolyComputes repeatCell :=
  (discardPrefix_computes.pair extractPrefix_computes).comp
    (WordList.mapWith_computes extractPrefix_computes)

theorem repeat_cell (ws : List (List Bool)) (w : List Bool) :
    repeatCell (pairBits (WordList.encode ws,w)) =
      WordList.encode (List.replicate ws.length w) := by
  simp only [repeatCell,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
    List.map_const']

noncomputable def stretchRun (x : List Bool) :=
  WordList.flatMapWith repeatCell (pairBits (x,x))

noncomputable def stretchProgram : PolyComputes stretchRun :=
  (id_computes.pair id_computes).comp (WordList.flatMapWith_computes repeatCellProgram)

theorem stretch_run (qs : List ℚ) :
    stretchRun (RationalArray.encode qs) = RationalArray.encode (stretchRows qs) := by
  unfold stretchRun RationalArray.encode
  rw [WordList.flatMapWith_encode _ _ _ (List.replicate qs.length)]
  · simp only [stretchRows,List.flatMap_map,List.map_flatMap,List.map_replicate]
  · intro w _
    rw [repeat_cell,List.length_map]

def denseRequest (k K Z : ℕ) (bs : List Bool) (qs : List ℚ) :=
  flagRequest k K Z bs (UnitBox.wireRow qs)

noncomputable def denseLift (x : List Bool) :=
  let y := discardPrefix x
  let z := discardPrefix y
  let data := discardPrefix z
  let row := stretchRun (discardPrefix data)
  let ans := pairBits (pairBits ((0:ℕ).bits,true::row),[])
  pairBits (extractPrefix x,pairBits (extractPrefix y,pairBits (extractPrefix z,
    pairBits (extractPrefix data,ans))))

noncomputable def denseLiftProgram : PolyComputes denseLift := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := b.comp b
  have data := z.comp b
  have row := (data.comp b).comp stretchProgram
  have ans := ((const_computes (0:ℕ).bits).pair ((const_computes [true]).append row)).pair
    (const_computes [])
  have p := a.pair ((b.comp a).pair ((z.comp a).pair ((data.comp a).pair ans)))
  unfold denseLift
  simpa only [Function.comp_def,List.singleton_append] using p

theorem dense_lift (k K Z : ℕ) (bs : List Bool) (qs : List ℚ) :
    denseLift (denseRequest k K Z bs qs) =
      flagRequest k K Z bs (distReply 0 (stretchRows qs) []) := by
  have e : UnitBox.wireRow qs = RationalArray.encode qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [UnitBox.wireRow,ih]
      rfl
  simp only [denseLift,denseRequest,flagRequest,extractPrefix_pairBits,discardPrefix_pairBits,
    e,stretch_run,distReply]

noncomputable def denseRun := controllerRun ∘ denseLift

noncomputable def denseProgram : PolyComputes denseRun :=
  denseLiftProgram.comp controllerProgram

theorem dense_success (k K Z : ℕ) (bs : List Bool) (qs : List ℚ) :
    denseRun (denseRequest k K Z bs qs) = controllerWord k K Z bs (stretchRows qs) := by
  have h := controller_success k K Z bs 0 (stretchRows qs).get []
  rw [← dist_reply,List.ofFn_get] at h
  rw [denseRun,Function.comp_apply,dense_lift,h]

noncomputable def denseMachine : Turing.TapePoly id id denseRun :=
  onTapes denseProgram

theorem dense_steps (k K Z : ℕ) (bs : List Bool) (qs : List ℚ) :
    (denseMachine.outputsFun (denseRequest k K Z bs qs)).steps ≤
      denseMachine.time.eval (denseCap k K Z bs.length qs) := by
  apply (denseMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact flags_size k K Z bs _

#print axioms paddedId
#print axioms streamIds
#print axioms streamCount
#print axioms streamHeader
#print axioms headerResult
#print axioms controllerWord
#print axioms plusOne
#print axioms plusOneProgram
#print axioms padCell
#print axioms padCellProgram
#print axioms pad_cell
#print axioms linkId
#print axioms linkIdProgram
#print axioms link_one
#print axioms link_bound
#print axioms linkLoop
#print axioms linkLoopProgram
#print axioms link_loop
#print axioms adapter_idStream
#print axioms idStreamProgram
#print axioms id_stream
#print axioms frameProgram
#print axioms countStreamProgram
#print axioms headerProgram
#print axioms useHeader
#print axioms useProgram
#print axioms maskLength
#print axioms maskLengthProgram
#print axioms centerLength
#print axioms centerLengthProgram
#print axioms firstLength
#print axioms firstLengthProgram
#print axioms centerStream
#print axioms centerStreamProgram
#print axioms headerRun
#print axioms headerRunProgram
#print axioms header_success
#print axioms controllerRun
#print axioms controllerProgram
#print axioms controller_success
#print axioms controllerMachine
#print axioms controller_steps
#print axioms stretchRows
#print axioms denseCap
#print axioms repeatCell
#print axioms repeatCellProgram
#print axioms repeat_cell
#print axioms stretchRun
#print axioms stretchProgram
#print axioms stretch_run
#print axioms denseRequest
#print axioms denseLift
#print axioms denseLiftProgram
#print axioms dense_lift
#print axioms denseRun
#print axioms denseProgram
#print axioms dense_success
#print axioms denseMachine
#print axioms dense_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
