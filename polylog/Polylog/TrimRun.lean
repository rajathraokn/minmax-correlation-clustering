import Polylog.TraceRun

/-! Drop one entry from the second list for each entry of the first list. The only evolving accumulator is a suffix of the initial word, so the input length itself bounds space. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)

section
def dropOne (w : Word) := WordList.tail (accum w)

noncomputable def dropOne_machine : PolyComputes dropOne :=
  let m := after accum_computes WordList.tail_computes
  m

theorem drop_fold (xs ys : List Word) :
    xs.foldl (operation dropOne []) (WordList.encode ys) =
      WordList.encode (ys.drop xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    have step : operation dropOne [] (WordList.encode ys) x = WordList.encode ys.tail := by
      change WordList.tail (accum (pack [] x (WordList.encode ys))) = _
      rw [accum_pack]
      cases ys with
      | nil => rfl
      | cons y l => exact WordList.tail_cons _ _
    rw [List.foldl_cons,step,ih,List.length_cons]
    cases ys <;> simp [List.drop_succ_cons]

noncomputable def trim (keys rows : Word) :=
  WordList.Fold.run dropOne Polynomial.X (pack keys [] rows)

noncomputable def trim_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => trim (f w) (g w)) :=
  after (pack_computes a (const_computes []) b)
    (WordList.Fold.run_computes dropOne_machine Polynomial.X)

theorem trim_encode (xs ys : List Word) :
    trim (WordList.encode xs) (WordList.encode ys) = WordList.encode (ys.drop xs.length) := by
  unfold trim
  rw [WordList.Fold.run_encode _ _ _ _ _ (WordList.encode ys).length]
  · exact drop_fold xs ys
  · intro n
    rw [drop_fold]
    exact WordList.length_encode_drop ys _
  · rw [Polynomial.eval_X,length_pack]

theorem trim_eq {I A : Type} (key : I → Word) (ans : A → Word) (l : List I) (h : List A) :
    trim (listKey key l) (listKey ans h) = listKey ans (h.drop l.length) := by
  simp only [listKey,trim_encode,List.length_map,List.map_drop]
end

/-! Truncation of a zip is automatic. Its encoding retains each matched reply once and allows first-match lookup without reconstructing the skipped rows. -/

section
noncomputable def matchRows (keys tape : Word) := WordList.Zip.run (pairBits (keys,tape))

noncomputable def match_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun w => matchRows (f w) (g w)) :=
  after (a.pair b) WordList.Zip.run_computes

theorem match_eq {I A : Type} (key : I → Word) (ans : A → Word) (l : List I) (h : List A) :
    matchRows (listKey key l) (listKey ans h) = listKey (duo key ans) (l.zip h) := by
  rw [matchRows,listKey,listKey,WordList.Zip.run_encode,List.zip_map,List.map_map]
  rfl

theorem zip_front {I A : Type} (l : List I) (h : List A) :
    l.zip (h.take l.length) = l.zip h := by
  induction l generalizing h with
  | nil => simp
  | cons i l ih => cases h <;> simp [ih]

theorem head_list {I : Type} (key : I → Word) (i : I) (l : List I) :
    WordList.head (listKey key (i::l)) = key i := WordList.head_cons _ _

theorem live_list {I : Type} (key : I → Word) (i : I) (l : List I) :
    listKey key (i::l) ≠ [] := WordList.cons_ne_nil _ _
end

/-! On an empty match keep the initial ledger. Otherwise recover it from the last paired answer, including when a later key is missing. -/

section
def finalBook (initial rows : Word) :=
  if decide (rows = []) then initial
  else discardPrefix (discardPrefix (WordList.head (WordList.reverse rows)))

noncomputable def final_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => finalBook (f w) (g w)) :=
  let last := after (after b WordList.reverse_computes) WordList.head_computes
  (after b isEmpty_computes).cond a (second (second last))

theorem final_eq {V I : Type} [LinearOrder V] (G : Graph V) (key : I → Word)
    (s : Ledger V) (z : List (I × Replay.Answer V)) :
    finalBook (book G s) (listKey (duo key (answer G)) z) = book G (lastBook s z) := by
  cases z with
  | nil => rfl
  | cons a z =>
    let e := duo key (answer G)
    have ne := live_list e a z
    have rev : WordList.reverse (listKey e (a::z)) = listKey e (a::z).reverse := by
      rw [listKey,listKey,WordList.reverse_encode,List.map_reverse]
    change finalBook (book G s) (listKey e (a::z)) = _
    rw [finalBook,ite_eq_right (by simpa only [decide_eq_true_eq] using ne),rev,
      lastBook,List.getLast?_eq_head?_reverse]
    cases hr : (a::z).reverse with
    | nil => simp at hr
    | cons p l =>
      rw [head_list]
      change discardPrefix (discardPrefix (pairBits (key p.1,pairBits (LabelBits.vector G p.2.1,book G p.2.2)))) =
        book G p.2.2
      rw [discardPrefix_pairBits,discardPrefix_pairBits]
end

end Polylog.Exact.ReadBits
