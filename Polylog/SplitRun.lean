import Polylog.SweepRun

/-! Take exactly one block by zipping with a list of the target length. Reverse the input and the result for the other block. The contents of the index list are immaterial. -/

namespace Polylog.Exact.RootBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open Fund.Packed (pairs point entryWord mask capture bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open LevelBits (vectorWord)
open JointBits (metric)
attribute [local irreducible] Model.run rootAnswer
attribute [local irreducible] WordList.mapWith

section
noncomputable def leftBlock (xs idx : Word) :=
  walk SparseBits.name [] (WordList.Zip.run (pairBits (xs,idx)))

noncomputable def leftBlock_machine {a b : Word → Word} (xs : PolyComputes a) (idx : PolyComputes b) :
    PolyComputes (fun w => leftBlock (a w) (b w)) :=
  walk_machine SparseBits.name_machine (const_computes [])
    (after (xs.pair idx) WordList.Zip.run_computes)

theorem firsts (xs ys idx : List Word) (size : xs.length = idx.length) :
    ((xs ++ ys).zip idx).map Prod.fst = xs := by
  induction xs generalizing idx with
  | nil => cases idx <;> simp_all
  | cons x xs ih =>
    cases idx with
    | nil => simp at size
    | cons i idx =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      exact congrArg (List.cons x) (ih idx size)

theorem leftBlock_eq (xs ys idx : List Word) (size : xs.length = idx.length) :
    leftBlock (WordList.encode (xs ++ ys)) (WordList.encode idx) = WordList.encode xs := by
  rw [leftBlock,WordList.Zip.run_encode]
  have ok := walk_eq (f := SparseBits.name) (c := []) ((xs ++ ys).zip idx) pairBits Prod.fst (by
    rintro ⟨x,y⟩ _
    rw [SparseBits.name,discardPrefix_pairBits,extractPrefix_pairBits])
  rw [firsts xs ys idx size] at ok
  exact ok

noncomputable def rightBlock (xs idx : Word) :=
  WordList.reverse (leftBlock (WordList.reverse xs) idx)

noncomputable def rightBlock_machine {a b : Word → Word} (xs : PolyComputes a) (idx : PolyComputes b) :
    PolyComputes (fun w => rightBlock (a w) (b w)) :=
  after (leftBlock_machine (after xs WordList.reverse_computes) idx) WordList.reverse_computes

theorem rightBlock_eq (xs ys idx : List Word) (size : ys.length = idx.length) :
    rightBlock (WordList.encode (xs ++ ys)) (WordList.encode idx) = WordList.encode ys := by
  rw [rightBlock,WordList.reverse_encode,List.reverse_append,
    leftBlock_eq _ _ _ ((List.length_reverse ..).trans size),
    WordList.reverse_encode,List.reverse_reverse]
end

/-! Restore both coordinate vectors from a single root solver response. An absent response is represented by two zero vectors as in the semantic history. -/

section
noncomputable def columns (idx ans : Word) :=
  if ans.head?.getD false then pairBits (leftBlock ans.tail idx,rightBlock ans.tail idx)
  else
    let zero := walk (fun _ => BinaryRational.encode 0) [] idx
    pairBits (zero,zero)

noncomputable def columns_machine {a b : Word → Word} (idx : PolyComputes a) (ans : PolyComputes b) :
    PolyComputes (fun w => columns (a w) (b w)) :=
  let v := after ans WordOperations.tail_computes
  let z := walk_machine (const_computes (BinaryRational.encode 0)) (const_computes []) idx
  (after ans head_computes).cond
    ((leftBlock_machine v idx).pair (rightBlock_machine v idx)) (z.pair z)

theorem columns_eq {I : Type} (l : List I) (k : I → Word) (a : Shared.LP.Answer I) :
    columns (listKey k l) (Model.vectorCode (a.map (Model.values l))) =
      pairBits (vectorWord l (Shared.LP.result a).1,vectorWord l (Shared.LP.result a).2) := by
  cases a with
  | none =>
    change pairBits (walk (fun _ => BinaryRational.encode 0) [] (listKey k l),
      walk (fun _ => BinaryRational.encode 0) [] (listKey k l)) = _
    rw [LevelBits.zeros]
    rfl
  | some p =>
    let x := (l.map p.1).map BinaryRational.encode
    let q := (l.map p.2).map BinaryRational.encode
    have hx : x.length = (l.map k).length := by simp [x]
    have hq : q.length = (l.map k).length := by simp [q]
    change columns (listKey k l) (true :: RationalArray.encode (l.map p.1 ++ l.map p.2)) =
      pairBits (vectorWord l p.1,vectorWord l p.2)
    rw [RationalArray.encode,List.map_append]
    change pairBits (leftBlock (WordList.encode (x ++ q)) (listKey k l),
      rightBlock (WordList.encode (x ++ q)) (listKey k l)) = _
    rw [listKey,leftBlock_eq _ _ _ hx,rightBlock_eq _ _ _ hq,vectorWord,vectorWord,
      JointBits.vector_eq,JointBits.vector_eq]
    rfl
end

/-! A single solver output gives the complete row. The second block is already the slack vector in pair order, so its double sum is exactly the clock. -/

section
noncomputable def row (xs ans : Word) :=
  let v := columns (cross xs xs) ans
  pairBits (OldBits.toMask xs xs,pairBits (clockWords (discardPrefix v),extractPrefix v))

noncomputable def row_machine {a b : Word → Word} (xs : PolyComputes a) (ans : PolyComputes b) :
    PolyComputes (fun w => row (a w) (b w)) :=
  let v := columns_machine (cross_machine xs xs) ans
  (OldBits.toMask_machine xs xs).pair ((after (second v) clock_machine).pair (first v))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}

theorem point_clock (full : G.verts = Finset.univ) (q : V × V → ℚ) :
    clockWords (vectorWord (pairs V) q) =
      BinaryRational.encode (Grid.value (G.verts ×ˢ G.verts) q) := by
  have nd : (pairs V).Nodup := (Finset.sort_nodup ..).product (Finset.sort_nodup ..)
  have sup : (pairs V).toFinset = G.verts ×ˢ G.verts := by
    ext p
    rw [full,List.mem_toFinset,Finset.mem_product]
    exact iff_of_true (Fund.Packed.covers p) ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  have h := clock_value (pairs V) nd q
  rw [sup,Fund.Packed.rational_eq] at h
  exact h

theorem row_eq (full : G.verts = Finset.univ) (a : Shared.LP.Answer (V × V)) :
    row (setKey node G.verts) (Model.vectorCode (a.map (Model.values (pairs V)))) =
      entryWord ⟨G.verts,point (Shared.LP.result a).1,
        Grid.value (G.verts ×ˢ G.verts) (Shared.LP.result a).2⟩ := by
  have ids : cross (setKey node G.verts) (setKey node G.verts) =
      listKey (duo node node) (pairs V) := by
    rw [full,setKey,cross_eq]
    rfl
  have m : OldBits.toMask (setKey node G.verts) (setKey node G.verts) = mask G.verts := by
    rw [full,OldBits.toMask_eq node node_injective]
  dsimp only [row]
  rw [ids,columns_eq,discardPrefix_pairBits,extractPrefix_pairBits,m,point_clock full]
  rfl

theorem trial_eq [DecidableRel G.hard] (full : G.verts = Finset.univ)
    (b k : ℕ) (T : Shared.Net V) :
    let a := (mainModel G (k / Units.den G) T).run (chooseScale G.verts.card b).meshSize
    row (setKey node G.verts) (Model.vectorCode (ScaleInput.trialValues G b k T)) =
      entryWord ⟨G.verts,point (Shared.LP.result a).1,
        Grid.value (G.verts ×ˢ G.verts) (Shared.LP.result a).2⟩ := by
  have order : (mainModel G (k / Units.den G) T).order = pairs V := by
    change G.verts.sort.product G.verts.sort = pairs V
    rw [full]
    rfl
  rw [ScaleInput.trialValues,Compile.result,order]
  exact row_eq full _
end

end Polylog.Exact.RootBits
