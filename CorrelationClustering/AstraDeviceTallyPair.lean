import CorrelationClustering.AstraDeviceDepthEmit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def tallyWord (n c : ℕ) (v : Tape) :=
  countFrame n.bits (countFrame c.bits v)

def tallyPair := seqTable (turnTable true countProgram) (turnTable true countProgram)
  (fun _ => .inl .next)

def tallyCost (n c : ℕ) := countTicks n.size n+1+countTicks c.size c

theorem tally_pair (n c : ℕ) (a t z v : Tape) :
    Stops tallyPair (.inl (.inl .next),a,t,false::z,tallyWord n c v)
      (.inr (.inr (true,true)),a,t,false::spreadCount n c z,v)
      (tallyCost n c) := by
  have g := count_redirect true (count_clean n.size n (Nat.size_le.mp le_rfl)
    z t a (countFrame c.bits v))
  have h := count_redirect true (count_clean c.size c (Nat.size_le.mp le_rfl)
    (unary n ++ false::z) t a v)
  rw [reply_bits] at g h
  exact seq_stops (q := turnTable true countProgram) (fun _ => .inl .next) g h

def tallyBoth := seqTable tallyPair tallyPair (fun _ => .inl (.inl .next))

theorem tally_both (n c : ℕ) (a t z v : Tape) :
    Stops tallyBoth (.inl (.inl (.inl .next)),a,t,false::z,tallyWord n c (tallyWord n c v))
      (.inr (.inr (.inr (true,true))),a,t,false::stampCount n c z,v)
      (tallyCost n c+1+tallyCost n c) := by
  exact seq_stops (q := tallyPair) (fun _ => .inl (.inl .next))
    (tally_pair n c a t z (tallyWord n c v)) (tally_pair n c a t (spreadCount n c z) v)

theorem tally_tail (n c : ℕ) (v : Tape) :
    tallyWord n c [] ++ v = tallyWord n c v := by
  simp [tallyWord,countFrame,pushChunk,List.append_assoc]

def tallyHeader (n c : ℕ) (t : Tape) := protect (tallyWord n c []).reverse t

theorem tally_copy (n c : ℕ) (a t z v : Tape) :
    Stops (spreadLoop false) (.next,a,tallyHeader n c t,true::true::false::false::z,v)
      (.done,a,t,false::z,tallyWord n c (tallyWord n c v))
      (spreadTicks 2 (tallyWord n c []).length) := by
  have g := spread_run false 2 (tallyWord n c []).reverse a t (false::z) v
  rw [List.length_reverse,show spreadWord false (tallyWord n c []).reverse = tallyWord n c []
    from List.reverse_reverse _,spreadCopies,spreadCopies,spreadCopies,List.nil_append,
    List.append_assoc,tally_tail,tally_tail] at g
  exact g

#print axioms tally_pair
#print axioms tally_both
#print axioms tally_tail
#print axioms tally_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
