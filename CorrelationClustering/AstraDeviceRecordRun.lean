import CorrelationClustering.AstraDeviceEntryPack
import CorrelationClustering.AstraDeviceChildFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem record_cap (n w k i t : ℕ) (hw : w ≤ n+1)
    (hi : i ≤ 13*k+100*(n+2)^3) (ht : t ≤ 16*(n+2)^3+4*i) :
    24*w+10*n+29+1+i+1+(t+2*w+3*w+4) ≤ 65*k+630*(n+2)^3 := by
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms record_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev ReadChildPC := Sum PoolPC (Sum SeekPC (Guard ReadPhase))
def startChild : ReadChildPC :=
  .inl (.inl (.start (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))
def runChild := seqTable packEntry entryChild (fun _ => startChild)
def recordEntry := seqTable runChild endEntry (fun _ => EndPC.erase)

/-- Two ordinary output words on stacks one and two. No unimplemented
probe or lookup remains in this transition trace. -/
def RecordTrace (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (i : ℕ) :=
  let result := (retainEntry (List.finRange n) U p tab c).1
  Stops recordEntry (liftCfg (fun q => Sum.inl (Sum.inl q)) (recordInput p U c tab))
    (.inr .done,wordBits result.1,wordBits (some result.2),[],[]) i

theorem record_run (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (len : tab.length ≤ n) {k : ℕ} (h : CleanTrace U p c k) :
    ∃ i ≤ 65*k+630*(n+2)^3, RecordTrace p U c tab i := by
  let result := (retainEntry (List.finRange n) U p tab c).1
  obtain ⟨i,bi,t,g⟩ := pool_entry p U c tab len h
  have space := (drive_space g.1).trans (Nat.add_le_add_right (child_space p U c tab len) _)
  have tail : t.length ≤ 16*(n+2)^3+4*i := by
    simp only [tapeSize] at space
    omega
  have a := seq_stops (q := entryChild) (fun _ => startChild) (child_input p U c tab) g
  have b := end_entry (wordBits result.1) (wordBits (some result.2)) t
  rw [show (wordBits result.1).length = labelWidth n from field_length _ _,
    show (wordBits (some result.2)).length = labelWidth n from field_length _ _] at b
  have run := seq_stops (q := endEntry) (fun _ => EndPC.erase) a b
  exact ⟨_,record_cap n _ k i t.length (Nat.size_le.mpr Nat.lt_two_pow_self)
    (bi.trans (child_time len)) tail,run⟩

#print axioms record_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
