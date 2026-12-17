import CorrelationClustering.AstraDeviceTallyPair

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def tallyMark : Table SpreadSeed
  | .first,_ => some (.a,.stay,.stay,.push false,.stay)
  | .a,_ => some (.b,.stay,.stay,.push false,.stay)
  | .b,_ => some (.c,.stay,.stay,.push true,.stay)
  | .c,_ => some (.done,.stay,.stay,.push true,.stay)
  | .start,_ => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

def tallyStage := seqTable tallyMark (spreadLoop false) (fun _ => .next)
def tallyBatch := seqTable (seqTable tallyStage tallyBoth (fun _ => .inl (.inl (.inl .next))))
  tallyMark (fun _ => .start)

def tallyWork (n c : ℕ) :=
  4+1+spreadTicks 2 (tallyWord n c []).length+1+(tallyCost n c+1+tallyCost n c)+1+1

theorem tally_batch (n c : ℕ) (a t z v : Tape) :
    Stops tallyBatch (.inl (.inl (.inl .first)),a,tallyHeader n c t,z,v)
      (.inr .done,a,t,stampCount n c z,v) (tallyWork n c) := by
  have g : Stops tallyMark (.first,a,tallyHeader n c t,z,v)
      (.done,a,tallyHeader n c t,true::true::false::false::z,v) 4 := ⟨rfl,rfl⟩
  have h : Stops tallyMark (.start,a,t,false::stampCount n c z,v)
      (.done,a,t,stampCount n c z,v) 1 := ⟨rfl,rfl⟩
  have p := seq_stops (q := spreadLoop false) (fun _ => .next) g (tally_copy n c a t z v)
  exact seq_stops (q := tallyMark) (fun _ => .start)
    (seq_stops (q := tallyBoth) (fun _ => .inl (.inl (.inl .next))) p
      (tally_both n c a t z v)) h

theorem tally_length (n c : ℕ) : (tallyWord n c []).length = 2*n.size+2*c.size+10 := by
  have len (x : Tape) : (tagged x).length = 2*x.length := by
    have e := protect_length x []
    rw [tagged_protect,List.length_append] at e
    simpa using e
  simp only [tallyWord,countFrame,pushChunk,List.length_append,len,List.length_reverse,
    Nat.size_eq_bits_len,List.length_cons,List.length_nil]
  omega

theorem tally_rate (n c : ℕ) : tallyWork n c+1 ≤ 42*(n+c)+202 := by
  have cost (x : ℕ) : countTicks x.size x ≤ 7*x+10 := by
    have cap (w y : ℕ) : digitTime w y ≤ 3*(y+w) := by
      induction w generalizing y with
      | zero => simp [digitTime]
      | succ w ih =>
        rw [digitTime]
        have := ih (y/2)
        omega
    unfold countTicks
    have := cap x.size x
    have hs : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hc : c.size ≤ c := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [tallyWork,tally_length,spreadTicks,tallyCost]
  have := cost n
  have := cost c
  omega

theorem tally_cap (hn : 0 < n) (S : Finset (Fin n)) :
    tallyWork n S.card+1 ≤ passBudget n := by
  have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
  apply (tally_rate n S.card).trans
  unfold passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

#print axioms tally_batch
#print axioms tally_length
#print axioms tally_rate
#print axioms tally_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
