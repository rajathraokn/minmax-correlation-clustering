import CorrelationClustering.AstraDeviceZipList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def indexKeys := seqTable counter zipKeys (fun _ => ZipKeyPC.start)
def indexTime (rows : BitRows n) :=
  countCost n (labelWidth n)+1+(labelWidth n+1+(n+1+zipBill rows))

theorem zip_run (rows : BitRows n) (order : rows.map Prod.fst = List.finRange n) (t v : Tape) :
    Stops indexKeys (.inl .start,unary n,keyQueries rows t,wordBits (n := n) none,v)
      (.inr .done,keyQueries rows [],keyIndex rows t,[],v) (indexTime rows) := by
  let x := wordBits (n := n) none
  let ys := candidates (List.finRange n) v
  have w : x.length = labelWidth n := field_length _ _
  have g := counter_run n x (keyQueries rows t) v
  dsimp only at g
  rw [w,vertex_stream] at g
  have r := zip_list rows [] t [] v
  simp only [order,List.length_nil,Nat.add_zero,List.reverse_nil,List.nil_append] at r
  have a := zip_clear x (keyQueries rows t) (unary n ++ (false::ys))
  rw [w] at a
  exact seq_stops (q := zipKeys) (fun _ => ZipKeyPC.start) g
    (stops_after a (stops_after (zip_count n (keyQueries rows t) ys) r))

#print axioms zip_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def findLabels := seqTable indexKeys seekKeys (fun _ => SeekKeyPC.next)

def findTime (rows : BitRows n) :=
  indexTime rows+1+(6*((bitAnswers rows).map Prod.snd).sum+2*rows.length+1)

/-- One key stream, no supplied row indices. The counter builds the
lookup table, then the search returns one label per input row. -/
theorem seek_all (rows : BitRows n) (order : rows.map Prod.fst = List.finRange n) (t : Tape) :
    ∃ k ≤ findTime rows,
      Stops findLabels (.inl (.inl .start),unary n,keyQueries rows t,wordBits (n := n) none,[])
        (.inr .done,[],keyIndex rows t,writtenIds ((bitAnswers rows).map Prod.fst) [],[]) k := by
  obtain ⟨i,b,r⟩ := seek_batch rows [] t []
  exact ⟨indexTime rows+1+i,Nat.add_le_add (le_refl _) b,
    seq_stops (q := seekKeys) (fun _ => SeekKeyPC.next) (zip_run rows order t []) r⟩

#print axioms seek_all
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
