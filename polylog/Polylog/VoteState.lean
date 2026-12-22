import Polylog.VoteFold
import Polylog.GreedyFlags
import Mathlib.Data.List.Zip

namespace Polylog.Exact.Faces
open Votes
open UnitBox (Word)
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def follow (s : Call I K) (p : Offer I K × Bool) :=
  if p.2 then propose s p.1 else s

def replayMask (l : List (Offer I K)) (cap : ℕ) (bs : List Bool) :=
  (l.zip bs).foldl follow (∅,cap)

theorem mask_next (xs : List (Offer I K)) (a : Offer I K) (ys : List (Offer I K))
    (cap : ℕ) (bs : List Bool) (len : bs.length = xs.length) (b : Bool) :
    replayMask (xs ++ a::ys) cap (bs++[b]) =
      follow (replayMask xs cap bs) (a,b) := by
  rw [replayMask,List.zip_append len.symm,List.foldl_append]
  simp [replayMask]

variable (ask : Queries I K) (testBit : Word → Bool) (ctx : Word)
    (l : List (Offer I K)) (cap : ℕ)

def Implements := ∀ bs : List Bool, bs.length ≤ l.length →
  let s := replayMask l cap bs
  test testBit ctx bs = ask s.1 s.2

theorem replay_prefix (spec : Implements ask testBit ctx l cap)
    (xs ys : List (Offer I K)) (e : l = xs++ys) :
    replayMask xs cap (history testBit ctx xs.length) =
      xs.foldl (accept ask) (∅,cap) := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [List.append_assoc,List.singleton_append] at e
    let bs := history testBit ctx xs.length
    have len : bs.length = xs.length := history_length ..
    have le : (bs++[true]).length ≤ l.length := by
      simp only [e,List.length_append,List.length_cons,List.length_nil,len]
      omega
    have bit := spec (bs++[true]) le
    rw [e,mask_next xs a ys cap bs len true] at bit
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,history,← ih (a::ys) e]
    change replayMask (xs ++ a::[]) cap (bs ++ [test testBit ctx (bs++[true])]) = _
    rw [mask_next xs a [] cap bs len]
    simp only [follow,ite_true] at bit ⊢
    rw [bit]
    rfl

theorem via_mask {order : List (I ⊕ K)} (spec : Implements ask testBit ctx (offers order cap) cap) :
    let a := answers testBit (ctx,(offers order cap).length)
    (if a.1 then some (replayMask (offers order cap) cap a.2).1 else none) =
      scanOffers order ask cap := by
  have init : test testBit ctx [] = ask ∅ cap := by
    have h := spec [] (Nat.zero_le _)
    simpa only [replayMask,List.zip_nil_right,List.foldl_nil] using h
  have result := replay_prefix ask testBit ctx (offers order cap) cap spec
    (offers order cap) [] (List.append_nil _).symm
  simp only [answers,scanOffers,init,result]

end Polylog.Exact.Faces
