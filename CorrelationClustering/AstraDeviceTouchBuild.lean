import CorrelationClustering.AstraDeviceTouchLabels

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive BuildTouchPC where
  | start | mask | member | flag | tag | init | mark
  | next | hit | take (h : Bool) | word (h u : Bool) | bit (h u : Bool)
  | put (h u : Bool) | close (h : Bool) | done
  deriving Fintype

/-- Reverse the paired mask alongside the split labels. Build a
query for every vertex, and index the labels of the hit vertices. -/
def buildTouch : Table BuildTouchPC
  | .start, (_,_,some b,_) => some (.start,.stay,.stay,.pop,.push b)
  | .start, (_,_,none,_) => some (.mask,.push false,.stay,.push false,.stay)
  | .mask, (_,some true,_,_) => some (.member,.stay,.pop,.stay,.stay)
  | .member, (_,some b,_,_) => some (.flag,.stay,.pop,.push b,.stay)
  | .flag, (_,some b,_,_) => some (.tag,.stay,.pop,.push b,.stay)
  | .tag, _ => some (.mask,.stay,.stay,.push true,.stay)
  | .mask, (_,some false,_,_) => some (.init,.stay,.stay,.stay,.stay)
  | .init, _ => some (.mark,.stay,.push false,.stay,.stay)
  | .mark, _ => some (.next,.stay,.push true,.stay,.stay)
  | .next, (_,_,some true,_) => some (.hit,.stay,.stay,.pop,.stay)
  | .hit, (_,_,some h,_) => some (.take h,.stay,.stay,.pop,.stay)
  | .take h, (_,_,some u,_) => some (.word h u,.push false,.stay,.pop,.stay)
  | .word h u, (_,_,_,some true) => some (.bit h u,.stay,.stay,.stay,.pop)
  | .bit h u, (_,_,_,some b) => some (.put h u,.push b,keepEdit h b,.stay,.pop)
  | .put h u, _ => some (.word h u,.push true,keepEdit h true,.stay,.stay)
  | .word h u, (_,_,_,some false) => some (.close h,.push u,keepEdit h true,.stay,.pop)
  | .close h, _ => some (.next,.push true,keepEdit h true,.stay,.stay)
  | .next, (_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem touch_move (t z v : Tape) :
    drive buildTouch (z.length+1) (.start,[],t,z,v) =
      some (.mask,[false],t,[false],z.reverse ++ v) := by
  induction z generalizing v with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::v)

#print axioms touch_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_mask (u h : Fin n → Bool) (xs ys : List (Fin n)) (v : Tape) :
    drive buildTouch (4*xs.length+3)
      (.mask,[false],bitPairs u h xs,bitPairs h u ys,v) =
      some (.next,[false],protect [false] [],bitPairs h u (xs.reverse ++ ys),v) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+3 = 4*xs.length+3+4 by omega]
    exact ih (i::ys)

#print axioms touch_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_copy (h u : Bool) (x a t z v : Tape) :
    drive buildTouch (3*x.length+2) (.word h u,a,t,z,protect x v) =
      some (.next,true::u::pushChunk x a,(if h then true::true::pushChunk x t else t),z,v) := by
  induction x generalizing a t with
  | nil => cases h <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+2 = 3*x.length+2+3 by omega,park_cons]
    cases h
    · exact ih (true::b::a) t
    · rw [park_cons]
      exact ih (true::b::a) (true::b::t)

#print axioms touch_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
