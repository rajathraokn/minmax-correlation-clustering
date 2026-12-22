import Polylog.FlatAccount

/-! A cubic polynomial in the actual word length is sufficient for the whole loop. The order can contain repeated query records. -/
namespace Polylog.Exact.FlatNet
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Net Query Clause)
open ScaleInput (add add_eq)
open BinaryArithmetic
open WordList.Fold

open ScaleInput (node)
open Polynomial (X)

noncomputable def allowance : Polynomial ℕ :=
  X + (2*X + 1)*(2*(10*X + 4*(X*(2*X + 2)) + 12) + 2)

theorem allowance_eq (n : ℕ) : allowance.eval n = n + storage n := by
  simp only [allowance,storage,limit,ScaleInput.bagBound,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]

noncomputable def install (w vs p : Word) :=
  WordList.Fold.run push allowance (pack (WordList.reverse w) vs p)

noncomputable def install_machine {f g h : Word → Word}
    (w : PolyComputes f) (vs : PolyComputes g) (p : PolyComputes h) :
    PolyComputes (fun x => install (f x) (g x) (h x)) :=
  let v := pack_computes (after w WordList.reverse_computes) vs p
  let m := after v (WordList.Fold.run_computes push_machine allowance)
  m

variable {V I : Type} [LinearOrder V] [Fintype V] (d : I → Word)
    (q : I → Query V) (Z : Finset V) (T : I → Net V)

theorem vertex_count (V : Type) [LinearOrder V] [Fintype V] :
    Fintype.card V ≤ (setKey node (Finset.univ : Finset V)).length := by
  have t := WordList.length_le_encode ((Finset.univ : Finset V).sort.map node)
  rw [List.length_map,Finset.length_sort,Finset.card_univ] at t
  exact t

theorem install_eq (Y : Finset V) (P : Net V) (l : List I) :
    install (listKey (payload node d q Z T) l) (setKey node (Finset.univ : Finset V)) (chunk node Y P) =
      chunk node Y (Net.splice q Z T P l) := by
  let w := l.map (payload node d q Z T)
  let vs := setKey node (Finset.univ : Finset V)
  let p := chunk node Y P
  let n := (pack (WordList.encode w.reverse) vs p).length
  have e : n = 2*(listKey (payload node d q Z T) l).length + 2*vs.length + p.length + 2 := by
    unfold n
    rw [length_pack,WordList.length_encode_reverse]
    rfl
  have a : Fintype.card V ≤ vs.length := vertex_count V
  have b : P.size + 1 ≤ p.length := joins_le node Y P
  rw [install,listKey,WordList.reverse_encode,WordList.Fold.run_encode _ _ _ _ _ (storage n)]
  · exact fold_eq node d q Z T vs Y P l
  · intro j
    rw [partial_eq node d q Z T]
    apply chunk_size (by omega)
    have h := dropped_size node d q Z T P l (l.length-j)
    omega
  · rw [allowance_eq]
    change 2*(WordList.encode w.reverse).length + 2*vs.length + storage n + 2 ≤ n + storage n
    rw [WordList.length_encode_reverse]
    unfold w
    unfold listKey at e
    omega

end Polylog.Exact.FlatNet
