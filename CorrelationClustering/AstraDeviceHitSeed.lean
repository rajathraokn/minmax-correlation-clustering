import CorrelationClustering.AstraDeviceHitStage

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def bitPairs (s u : Fin n → Bool) (xs : List (Fin n)) := framed (fun i => [s i,u i]) xs
def rowFlags (s u : Fin n → Bool) (xs : List (Fin n)) :=
  framed (fun i => [s i && !u i]) xs

inductive SeedPC where
  | start | next | row | col (s : Bool) | mark (u : Bool) | tag | done
  deriving Fintype

/-- Turn the two original masks into a stream of eligible rows
and a column accumulator. No row or column is assumed symmetric. -/
def seedHits : Table SeedPC
  | .start, _ => some (.next,.stay,.push false,.stay,.push false)
  | .next, (_,_,some true,_) => some (.row,.stay,.stay,.pop,.stay)
  | .row, (_,_,some s,_) => some (.col s,.stay,.stay,.pop,.stay)
  | .col s, (_,_,some u,_) => some (.mark u,.stay,.push false,.pop,.push (s && !u))
  | .mark u, _ => some (.tag,.stay,.push u,.stay,.push true)
  | .tag, _ => some (.next,.stay,.push true,.stay,.stay)
  | .next, (_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem hit_seed_rows (s u : Fin n → Bool) (xs ys : List (Fin n)) (a z : Tape) :
    Stops seedHits (.next,a,bitPairs u (fun _ => false) ys,bitPairs s u xs ++ z,rowFlags s u ys)
      (.done,a,bitPairs u (fun _ => false) (xs.reverse ++ ys),z,rowFlags s u (xs.reverse ++ ys))
      (5*xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 5*(xs.length+1)+1 = 5*xs.length+1+5 by omega]
    exact ⟨(ih (i::ys)).1,rfl⟩

#print axioms hit_seed_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskFeed (S U : Finset (Fin n)) :=
  bitPairs (maskBit S) (maskBit U) (List.finRange n).reverse

theorem hit_seed (S U : Finset (Fin n)) (a z : Tape) :
    let xs := List.finRange n
    Stops seedHits (.start,a,[],maskFeed S U ++ z,[])
      (.done,a,bitPairs (maskBit U) (fun _ => false) xs,z,rowFlags (maskBit S) (maskBit U) xs)
      (5*n+2) := by
  intro xs
  have g := hit_seed_rows (maskBit S) (maskBit U) xs.reverse [] a z
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show xs.length = n from List.length_finRange] at g
  exact ⟨g.1,rfl⟩

#print axioms hit_seed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_size (s u : Fin n → Bool) (xs : List (Fin n)) :
    (bitPairs s u xs).length = 3*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (true::s i::u i::bitPairs s u xs).length = _
    simp only [List.length_cons]
    omega

#print axioms hit_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
