import CorrelationClustering.AstraDeviceCensusPass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passRaw (ps : List (GridPass n)) := blocksFeed (passBlocks ps) [false]

def relayWriter := seqTable relay passWriter (fun _ => CraftPC.next)

def relayWriterTime (ps : List (GridPass n)) :=
  4*(passRaw ps).length+2+1+passWriterCost ps

theorem relay_blocks (ps : List (GridPass n)) (a t x v : Tape) :
    Stops relayWriter (.inl .start,protect (passRaw ps).reverse (protect (passTail n).reverse t),
        false::a,x,v)
      (.inr .done,t,seriesFeed centreEnc ps a,x,protect (passRaw ps).reverse v)
      (relayWriterTime ps) := by
  have h := relay_run (protect (passTail n).reverse t) (passRaw ps) (false::a) x v
  rw [show passRaw ps ++ x = blocksFeed (passBlocks ps) (false::x) from
    (child_feed_append (passBlocks ps) [false] x).symm] at h
  exact seq_stops (fun _ => CraftPC.next) h
    (pass_writer ps a t x (protect (passRaw ps).reverse v))

#print axioms relay_blocks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passSource := seqTable relayWriter census (fun _ => CensusPC.ini)

def passSourceTime (ps : List (GridPass n)) := relayWriterTime ps+1+censusTime ps

def passSourceInput (ps : List (GridPass n)) (U : Finset (Fin n)) (t x v : Tape) : Four Tape :=
  (protect (passRaw ps).reverse (protect (passTail n).reverse []),
    false::protect (packedMask U).reverse (false::t),x,v)

theorem pass_source (ps : List (GridPass n)) (U : Finset (Fin n)) (t x v : Tape) :
    Stops passSource (.inl (.inl .start),passSourceInput ps U t x v)
      (.inr .fin,counterInput ps U t x (protect (passRaw ps).reverse v)) (passSourceTime ps) := by
  exact seq_stops (fun _ => CensusPC.ini)
    (relay_blocks ps (protect (packedMask U).reverse (false::t)) [] x v)
    (census_pass ps U t x (protect (passRaw ps).reverse v))

#print axioms pass_source
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
