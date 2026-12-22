import Polylog.EdgeRun

/-! All selected strips are tested in the given order, retaining duplicates for entry counts and accepting both universal tests on an empty list. -/

namespace Polylog.Exact.CounterBits
open Compile Work Fund Windows Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open ReadBits (everyRow everyRow_machine everyRow_eq)
open RadialBits (Knows)
open DialBits (Ready bookRank bookRank_eq bookRank_machine bookCoord bookCoord_eq bookCoord_machine
  represents_book lower_eq upper_eq middle_eq hits hits_machine amount amount_machine)
open ProbeBits (sieve sieve_machine sieve_eq)
open ScoreBits (findRank findRank_machine)
open BinaryRational (encode)
attribute [local irreducible] WordList.mapWith WordList.Lookup.run ProbeBits.sieve
attribute [local irreducible] ScoreBits.findRank DialBits.bookCoord DialBits.bookRank

section
noncomputable def survives (q ks : Word) := everyRow (below 2) q ks
noncomputable def earns (q ks : Word) := everyRow past q ks
noncomputable def touches (q ks : Word) := amount (sieve (across 0) q ks)

noncomputable def survives_machine {a b : Word → Word} (q : PolyComputes a) (ks : PolyComputes b) :
    PolyComputes (fun w => [survives (a w) (b w)]) :=
  everyRow_machine (below_machine 2) q ks

noncomputable def earns_machine {a b : Word → Word} (q : PolyComputes a) (ks : PolyComputes b) :
    PolyComputes (fun w => [earns (a w) (b w)]) :=
  everyRow_machine past_machine q ks

noncomputable def touches_machine {a b : Word → Word} (q : PolyComputes a) (ks : PolyComputes b) :
    PolyComputes (fun w => touches (a w) (b w)) :=
  after (sieve_machine (across_machine 0) q ks) amount_machine

theorem length_bits {A : Type} (f : A → Word) (xs : List A) :
    amount (listKey f xs) = xs.length.bits := by
  rw [DialBits.amount,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,
    List.length_replicate,List.length_map]
end

/-! A failed upper test cancels all entries for this vertex, so the count of lower hits is only used when every upper test passes. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem survives_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (v : V) :
    survives (pack env rows (node v)) (listKey (duo key Nat.bits) w) =
      (P.book (B.windows y)).live w v := by
  rw [survives,Windows.live]
  exact everyRow_eq _ _ _ (fun a _ => upper_ok ok ready v a)

theorem earns_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (v : V) :
    earns (pack env rows (node v)) (listKey (duo key Nat.bits) w) =
      w.all (WindowLogic.passed (P.book (B.windows y)) v) := by
  exact everyRow_eq _ _ _ (fun a _ => past_ok ok ready v a)

theorem touches_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (v : V) :
    touches (pack env rows (node v)) (listKey (duo key Nat.bits) w) =
      (WindowLogic.lowerHits (P.book (B.windows y)) w v).length.bits := by
  let W := P.book (B.windows y)
  let lo := fun a : I × ℕ => decide (W.left a ≤ W.y a.1 v)
  rw [touches,sieve_eq (duo key Nat.bits) w lo (fun a _ => low_ok ok ready v a),length_bits]
  rfl
end

/-! Compute both entries jointly by binary addition, using a one-bit payment increment and the full encoded count of surviving lower hits. -/

section
def augment (old x y : Word) :=
  pairBits (ScaleInput.add (extractPrefix old) x,ScaleInput.add (discardPrefix old) y)

noncomputable def augment_machine {a b c : Word → Word}
    (old : PolyComputes a) (x : PolyComputes b) (y : PolyComputes c) :
    PolyComputes (fun w => augment (a w) (b w) (c w)) :=
  (NatOps.add (first old) x).pair (NatOps.add (second old) y)

theorem augment_eq (a b x y : ℕ) :
    augment (pairBits (a.bits,b.bits)) x.bits y.bits = pairBits ((a+x).bits,(b+y).bits) := by
  rw [augment,extractPrefix_pairBits,discardPrefix_pairBits,ScaleInput.add_eq,ScaleInput.add_eq]

noncomputable def payments (q ks old : Word) :=
  augment old (if survives q ks then touches q ks else Nat.bits 0)
    (if earns q ks then Nat.bits 1 else Nat.bits 0)

noncomputable def payments_machine {a b c : Word → Word} (q : PolyComputes a)
    (ks : PolyComputes b) (old : PolyComputes c) :
    PolyComputes (fun w => payments (a w) (b w) (c w)) :=
  let zero := const_computes (Nat.bits 0)
  augment_machine old ((survives_machine q ks).cond (touches_machine q ks) zero)
    ((earns_machine q ks).cond (const_computes (Nat.bits 1)) zero)

theorem choose_bits (flag : Bool) (x y : ℕ) :
    (if flag then x.bits else y.bits) = (if flag then x else y).bits := by
  cases flag <;> rfl
end

end Polylog.Exact.CounterBits
