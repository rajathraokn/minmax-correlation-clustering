import CorrelationClustering.AstraDeviceSpreadLayout

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive SpreadSeed where
  | start | first | a | b | c | done
  deriving Fintype

def spreadSeed : Table SpreadSeed
  | .start,_ => some (.first,.push false,.stay,.stay,.push false)
  | .first,_ => some (.a,.push false,.stay,.stay,.push false)
  | .a,_ => some (.b,.push true,.stay,.stay,.stay)
  | .b,_ => some (.c,.push false,.stay,.stay,.stay)
  | .c,_ => some (.done,.push true,.stay,.stay,.stay)
  | _,_ => none

def spreadEnd : Table SpreadSeed
  | .first,_ => some (.a,.push false,.stay,.stay,.stay)
  | q,t => spreadSeed q t

def spreadBuild := seqTable (seqTable spreadSeed (spreadLoop true) (fun _ => .next))
  spreadEnd (fun _ => .first)

def spreadCost (c : ℕ) (x : Tape) := 5+1+spreadTicks c x.length+1+4

theorem spread_build (c : ℕ) (x a t z v : Tape) :
    Stops spreadBuild (.inl (.inl .start),a,protect x t,unary c ++ false::z,v)
      (.inr .done,protect (spreadRow c x).reverse a,t,z,false::false::v) (spreadCost c x) := by
  let w := true::false::true::false::false::a
  let u := spreadCopies c (spreadWord true x) ++ w
  have g : Stops spreadSeed (.start,a,protect x t,unary c ++ false::z,v)
      (.done,w,protect x t,unary c ++ false::z,false::false::v) 5 := ⟨rfl,rfl⟩
  have h := spread_run true c x (false::false::v) t z w
  have j : Stops spreadEnd (.first,u,t,z,false::false::v)
      (.done,protect (spreadRow c x).reverse a,t,z,false::false::v) 4 := by
    rw [← spread_layout]
    exact ⟨rfl,rfl⟩
  exact seq_stops (q := spreadEnd) (fun _ => .first)
    (seq_stops (q := spreadLoop true) (fun _ => .next) g h) j

def spreadBatch := seqTable spreadBuild (turnTable false (spreadLoop false)) (fun _ => .next)

def spreadCount (n c : ℕ) (z : Tape) := unary c ++ false::(unary n ++ false::z)

def spreadBlock (n c : ℕ) (x v : Tape) := spreadCopies n (spreadRow c x) ++ false::false::v

def spreadTime (n c : ℕ) (x : Tape) := spreadCost c x+1+spreadTicks n (spreadRow c x).length

theorem spread_batch (n c : ℕ) (x a t z v : Tape) :
    Stops spreadBatch (.inl (.inl (.inl .start)),a,protect x t,spreadCount n c z,v)
      (.inr .done,a,t,z,spreadBlock n c x v) (spreadTime n c x) := by
  have g := spread_build c x a t (unary n ++ false::z) v
  have h := count_redirect false
    (spread_run false n (spreadRow c x).reverse t a z (false::false::v))
  rw [List.length_reverse,show spreadWord false (spreadRow c x).reverse = spreadRow c x
    from List.reverse_reverse _] at h
  exact seq_stops (q := turnTable false (spreadLoop false)) (fun _ => .next) g h

def spreadPair := seqTable spreadBatch spreadBatch (fun _ => .inl (.inl (.inl .start)))

def spreadWork (n c : ℕ) (x y : Tape) := spreadTime n c y+1+spreadTime n c x

theorem spread_pair (n c : ℕ) (x y a t z v : Tape) :
    Stops spreadPair (.inl (.inl (.inl (.inl .start))),a,protect y (protect x t),
      spreadCount n c (spreadCount n c z),v)
      (.inr (.inr .done),a,t,z,spreadBlock n c x (spreadBlock n c y v)) (spreadWork n c x y) := by
  exact seq_stops (q := spreadBatch) (fun _ => .inl (.inl (.inl .start)))
    (spread_batch n c y a (protect x t) (spreadCount n c z) v) (spread_batch n c x a t z _)

#print axioms spread_build
#print axioms spread_batch
#print axioms spread_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
