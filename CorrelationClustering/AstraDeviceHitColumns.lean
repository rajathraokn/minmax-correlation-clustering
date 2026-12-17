import CorrelationClustering.AstraDeviceHitSeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def addHits (r : Bool) (u h line : Fin n → Bool) (j : Fin n) :=
  h j || (r && u j && line j)

inductive HitPC where
  | next | row | col (r : Bool) | testBit (r : Bool)
  | update (r b : Bool) | tag (r : Bool) | back | flag | member | mark | done
  deriving Fintype

def scanHits : Table HitPC
  | .next, (_,_,_,some true) => some (.row,.stay,.stay,.push false,.pop)
  | .row, (_,_,_,some r) => some (.col r,.stay,.stay,.stay,.pop)
  | .col r, (_,some true,_,_) => some (.testBit r,.stay,.pop,.stay,.stay)
  | .testBit r, (some b,some u,_,_) => some (.update r (r && u && b),.pop,.pop,.push u,.stay)
  | .update r b, (_,some h,_,_) => some (.tag r,.stay,.pop,.push (h || b),.stay)
  | .tag r, _ => some (.col r,.stay,.stay,.push true,.stay)
  | .col _, (_,some false,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,some true,_) => some (.flag,.stay,.stay,.pop,.stay)
  | .flag, (_,_,some h,_) => some (.member,.stay,.push h,.pop,.stay)
  | .member, (_,_,some u,_) => some (.mark,.stay,.push u,.pop,.stay)
  | .mark, _ => some (.back,.stay,.push true,.stay,.stay)
  | .back, (_,_,some false,_) => some (.next,.stay,.stay,.pop,.stay)
  | .next, (_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | _, _ => none

theorem hit_forward (r : Bool) (u h line : Fin n → Bool) (xs ys : List (Fin n)) (a z v : Tape) :
    let k := addHits r u h line
    drive scanHits (4*xs.length+1)
      (.col r,xs.map line ++ a,bitPairs u h xs,bitPairs k u ys ++ z,v) =
      some (.back,a,[false],bitPairs k u (xs.reverse ++ ys) ++ z,v) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons i xs ih =>
    intro k
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
    exact ih (i::ys)

#print axioms hit_forward
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_backward (u k : Fin n → Bool) (xs ys : List (Fin n)) (a z v : Tape) :
    drive scanHits (4*xs.length+1)
      (.back,a,bitPairs u k ys,bitPairs k u xs ++ z,v) =
      some (.next,a,bitPairs u k (xs.reverse ++ ys),z,v) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
    exact ih (i::ys)

#print axioms hit_backward
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_line (r : Bool) (u h line : Fin n → Bool) (xs : List (Fin n)) (a z v : Tape) :
    drive scanHits (8*xs.length+4)
      (.next,xs.map line ++ a,bitPairs u h xs,z,true::r::v) =
      some (.next,a,bitPairs u (addHits r u h line) xs,z,v) := by
  have p := hit_forward r u h line xs [] a z v
  dsimp only at p
  have q := hit_backward u (addHits r u h line) xs.reverse [] a z v
  rw [List.append_nil] at p
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at q
  rw [show 8*xs.length+4 = 4*xs.length+1+(4*xs.length+1)+2 by omega]
  exact (drive_join _ p _).trans q

#print axioms hit_line
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
