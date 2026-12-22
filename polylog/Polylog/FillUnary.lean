import Polylog.GraphInitial

/-! Grow a unary word until a monotone test fires. The iteration cap
is another word's length. This gives both ceiling logs and bounded
binary to unary conversion without an unbounded numerical loop. -/
namespace Polylog.Exact.Fill
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold

def stepIf (done : Word → Bool) (x : Word) :=
  if done (pairBits (items x,accum x)) then accum x else true :: accum x

noncomputable def stepIf_machine {d : Word → Bool} (hd : PolyComputes (fun x => [d x])) :
    PolyComputes (stepIf d) :=
  (after (items_computes.pair accum_computes) hd).cond accum_computes
    (Compile.prepend true accum_computes)

variable {done : Word → Bool} {key : Word} {n : ℕ}

theorem fold_eq (ok : ∀ a : Word, done (pairBits (key,a)) = decide (n ≤ a.length))
    (xs : List Word) (k : ℕ) (hk : k ≤ n) :
    xs.foldl (operation (stepIf done) key) (List.replicate k true) =
      List.replicate (min n (k+xs.length)) true := by
  induction xs generalizing k with
  | nil => simp [Nat.min_eq_right hk]
  | cons w xs ih =>
    rw [List.foldl_cons,List.length_cons]
    have step : operation (stepIf done) key (List.replicate k true) w =
        List.replicate (min n (k+1)) true := by
      change stepIf done (pack key w (List.replicate k true)) = _
      rw [stepIf,items_pack,accum_pack,ok,List.length_replicate]
      by_cases h : n ≤ k
      · simp [h,show min n (k+1) = k by omega]
      · simp [h,show min n (k+1) = k+1 by omega,List.replicate_succ]
    rw [step,ih _ (Nat.min_le_left ..)]
    congr 1
    omega

noncomputable def run (d : Word → Bool) (c u : Word) :=
  WordList.Fold.run (stepIf d) (3*Polynomial.X+2)
    (pack (WordList.repeatWords (pairBits (u,[]))) c [])

noncomputable def run_machine {c u : Word → Word} (hd : PolyComputes (fun x => [done x]))
    (a : PolyComputes c) (b : PolyComputes u) :
    PolyComputes (fun x => run done (c x) (u x)) :=
  let v := after (b.pair (const_computes [])) WordList.repeatWords_computes
  after (pack_computes v a (const_computes []))
    (WordList.Fold.run_computes (stepIf_machine hd) (3*Polynomial.X+2))

theorem run_eq (ok : ∀ a : Word, done (pairBits (key,a)) = decide (n ≤ a.length))
    (u : Word) (le : n ≤ u.length) : run done key u = List.replicate n true := by
  let xs := List.replicate u.length ([] : Word)
  have size : xs.length = u.length := List.length_replicate ..
  have bound : n ≤ (WordList.encode xs).length :=
    le.trans (by rw [← size]; exact WordList.length_le_encode xs)
  rw [run,WordList.repeatWords_pair,WordList.Fold.run_encode _ _ _ _ _ n]
  · simpa only [size,List.replicate_zero,Nat.zero_add,Nat.min_eq_left le] using
      fold_eq ok xs 0 (Nat.zero_le _)
  · intro j
    change ((xs.take j).foldl (operation (stepIf done) key) []).length ≤ n
    rw [show (List.take j xs).foldl (operation (stepIf done) key) [] =
        List.replicate (min n (0+(xs.take j).length)) true from fold_eq ok _ 0 (Nat.zero_le _),
      List.length_replicate]
    exact Nat.min_le_left ..
  · change 2*(WordList.encode xs).length + 2*key.length+n+2 ≤
      Polynomial.eval (pack (WordList.encode xs) key []).length (3*Polynomial.X+2)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      length_pack,List.length_nil]
    omega

end Polylog.Exact.Fill
