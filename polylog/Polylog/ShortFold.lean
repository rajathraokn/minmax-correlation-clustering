import Polylog.WordAgree

/-! Appending, skipping or prepending an item uses at most the space
that the item occupied in the input list. The one-step bound even holds
on arbitrary accumulators, so it requires no parsing invariant. -/
namespace Polylog.Exact.ShortFold
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold

def Short (f : Word → Word) :=
  ∀ a w : Word, (operation f [] a w).length ≤ a.length + 2*w.length + 2

theorem bounded {f : Word → Word} (h : Short f) (xs : List Word) (a : Word) :
    (xs.foldl (operation f []) a).length ≤ a.length + (WordList.encode xs).length := by
  induction xs generalizing a with
  | nil => simp [WordList.encode]
  | cons w xs ih =>
    rw [List.foldl_cons,WordList.encode,WordList.length_cons]
    exact (ih _).trans (by have := h a w; omega)

noncomputable def run (f : Word → Word) (w : Word) :=
  WordList.Fold.run f (3*Polynomial.X+2) (pack w [] [])

noncomputable def machine {f : Word → Word} (m : PolyComputes f) : PolyComputes (run f) :=
  (pack_computes id_computes (const_computes []) (const_computes [])).comp
    (WordList.Fold.run_computes m (3*Polynomial.X+2))

theorem eq {f : Word → Word} (h : Short f) (xs : List Word) :
    run f (WordList.encode xs) = xs.foldl (operation f []) [] := by
  rw [run,WordList.Fold.run_encode _ _ _ _ _ (WordList.encode xs).length]
  · intro j
    exact (bounded h (xs.take j) []).trans (by simpa using WordList.length_encode_take xs j)
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      length_pack,List.length_nil]
    omega

end Polylog.Exact.ShortFold
