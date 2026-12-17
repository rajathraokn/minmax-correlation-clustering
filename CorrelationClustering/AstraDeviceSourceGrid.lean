import CorrelationClustering.AstraDeviceSourceBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem stops_space {p : Table Q} {a b d : Config Q} {i j : ℕ}
    (h : Stops p a b i) (g : drive p j a = some d) :
    j ≤ i ∧ tapeSize d ≤ tapeSize a + 4*i := by
  have le : j ≤ i := by
    by_contra! f
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [show j = i+(k+1) by omega,drive_join _ h.1,drive,h.2] at g
    contradiction
  exact ⟨le,(drive_space g).trans (by omega)⟩

#print axioms stops_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def readGrid := seqTable sourceReader sharedGrid (fun _ => Sum.inl (Sum.inl (Sum.inl CountPC.start)))

def readStart (a : Tape) : Config (Sum (Sum IngestPC MarshalPC)
    (Sum (Sum (Sum CountPC BroadcastPC) (Sum DistributePC RepeatPC)) (Gather RowMachine))) :=
  (Sum.inl (Sum.inl IngestPC.width),a,([] : Tape),([] : Tape),([] : Tape))

def SourceTrace (a : Tape) (v : Fin n → List (Mark (Fin n))) (i : ℕ) :=
  Stops readGrid (readStart a) (.inr (.inr (.inr .next)),[],gridTape v,[],[]) i

theorem source_grid (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (v : Fin n → List (Mark (Fin n))) (i : ℕ)
    (h : RowGrid (rowArgs ps U tab) v i) :
    SourceTrace (sourceRecords ps U tab) v
      (readerCost ps tab+1+(sharedCost ps tab+1+i)) := by
  exact seq_stops (q := sharedGrid) (fun _ => Sum.inl (Sum.inl (Sum.inl CountPC.start)))
    (source_run ps U tab) (shared_grid ps U tab v i h)

#print axioms source_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def SourceBound (a : Tape) (v : Fin n → List (Mark (Fin n))) (k : ℕ) :=
  a.length ≤ k ∧ ∃ i ≤ 1235522*k, SourceTrace a v i ∧
    ∀ j d, drive readGrid j (readStart a) = some d → j ≤ i ∧ tapeSize d ≤ 4942089*k

theorem source_space {a : Tape} {v : Fin n → List (Mark (Fin n))} {i k : ℕ}
    (len : a.length ≤ k) (time : i ≤ 1235522*k) (h : SourceTrace a v i) :
    SourceBound a v k := by
  refine ⟨len,i,time,h,fun j d g => ?_⟩
  obtain ⟨le,size⟩ := stops_space h g
  simp only [tapeSize,readStart,List.length_nil,add_zero] at size
  exact ⟨le,size.trans (by omega)⟩

#print axioms source_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
