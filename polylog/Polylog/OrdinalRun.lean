import Polylog.AllocateRun

/-! Filter the original strip numbers directly. Empty or repeated strip payloads cannot cause two distinct starts to share a key. -/

namespace Polylog.Exact.DialBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open ActiveBits (atMost atMost_machine atMost_eq)
open JointBits (scale scale_eq scale_machine mul mul_eq mul_machine)
open ProbeBits (data leQ leQ_eq leQ_machine sieve sieve_machine sieve_eq sieve_set)
open QueryBits (rowAvg rowAvg_machine rowAvg_eq)
open BinaryRational (encode natWords natWords_bits natWords_computes)
open StripBits (plusQ plusQ_machine rowAt rowAt_machine rowAt_eq cheap cheap_machine cheap_eq)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset
attribute [local irreducible] StripBits.rowAt ProbeBits.sieve

section
noncomputable def eligible (w : Word) :=
  let env := extractPrefix w
  let row := rowAt (pairBits (extractPrefix env,discardPrefix w))
  cheap (pairBits (discardPrefix env,row))

noncomputable def eligible_machine : PolyComputes (fun w => [eligible w]) :=
  let row := after ((first extractPrefix_computes).pair discardPrefix_computes) rowAt_machine
  let m := after ((second extractPrefix_computes).pair row) cheap_machine
  m

noncomputable def retained (m a y u h s : Word) :=
  let p := UnaryResources.lengthBits u
  let env := pairBits (pack (pairBits (m,a)) y p,pairBits (h,s))
  sieve eligible env (indices u)

noncomputable def retained_machine {f g i j k l : Word → Word}
    (m : PolyComputes f) (a : PolyComputes g) (y : PolyComputes i)
    (u : PolyComputes j) (h : PolyComputes k) (s : PolyComputes l) :
    PolyComputes (fun w => retained (f w) (g w) (i w) (j w) (k w) (l w)) :=
  let p := after u UnaryResources.lengthBits_computes
  let env := (pack_computes (m.pair a) y p).pair (h.pair s)
  sieve_machine eligible_machine env (after u indices_machine)
end

/-! The numerical order of the surviving keys agrees with the order isomorphism used by the abstract window bank. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] (B : Bank V I) (i : I)
    (d : V → V → ℚ) (a : Finset V)

theorem retained_eq (val : B.y₀ i = fun u => Shared.avg a (d u)) :
    retained (data node d) (setKey node a) (setKey node B.pts)
      (List.replicate B.P true) B.H.bits B.s.bits = setKey Nat.bits (B.available i) := by
  conv_rhs => unfold setKey
  rw [retained,UnaryResources.lengthBits_eq,indices_eq,List.length_replicate,
    ← PadBits.light_indices B i]
  refine sieve_eq Nat.bits (List.range B.P) _ (fun k _ => ?_)
  dsimp only [eligible]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,extractPrefix_pairBits,
    discardPrefix_pairBits,rowAt_eq _ _ _ B.fit,cheap_eq,val]

noncomputable def amount (xs : Word) := UnaryResources.lengthBits (Unary.count xs)

noncomputable def amount_machine : PolyComputes amount :=
  let m := after Unary.count_machine UnaryResources.lengthBits_computes
  m

theorem amount_eq {α : Type} [LinearOrder α] (c : α → Word) (s : Finset α) :
    amount (setKey c s) = s.card.bits := by
  rw [amount,setKey,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,List.length_replicate,
    List.length_map,Finset.length_sort]
end

/-! On an out-of-range ordinal the bank returns P. Check the length first since an empty word can itself encode a legitimate strip number. -/

section
noncomputable def slotWord (p xs j : Word) :=
  if ActiveBits.atMost (amount xs) j then p else ScoreBits.cellAt j xs

noncomputable def slotWord_machine {a b d : Word → Word} (p : PolyComputes a)
    (xs : PolyComputes b) (j : PolyComputes d) :
    PolyComputes (fun w => slotWord (a w) (b w) (d w)) :=
  (ActiveBits.atMost_machine (after xs amount_machine) j).cond p (ScoreBits.cellAt_machine j xs)

theorem slotWord_eq {V I : Type} (B : Bank V I) (i : I) (j : ℕ) :
    slotWord B.P.bits (setKey Nat.bits (B.available i)) j.bits = (B.slot i j).bits := by
  rw [slotWord,amount_eq,ActiveBits.atMost_eq,Bank.slot]
  by_cases h : j < (B.available i).card
  · have hs : j < (B.available i).sort.length := by simpa only [Finset.length_sort] using h
    rw [dite_eq_left h,Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,
      ite_eq_right (by simp [not_le_of_gt h]),ScoreBits.cellAt,setKey,listKey,
      WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem hs]
    rfl
  · rw [dite_eq_right h,ite_eq_left (by simp [le_of_not_gt h])]
end

end Polylog.Exact.DialBits
