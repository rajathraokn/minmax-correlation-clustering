import CorrelationClustering.AstraDeviceHeavyStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_flags (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) :
    splitFlags U f b = framed (fun c => [(codeTest (f c) b).1,maskBit U c]) (List.finRange n) := by
  have eq (c) : decide (f c = b) = (codeTest (f c) b).1 := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,(codeTest_spec _ _).1]
  simp only [splitFlags,eq]

#print axioms split_flags
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def headerCall := seqTable heavyHeader gridCall
  (fun _ => Sum.inl (Guard.start (readStart []).1))
def heavyGrid := seqTable headerCall heavyTable (fun _ => HeavyPC.start)

def heavyOutput (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z v : Tape) : Four Tape :=
  ([],gridTape f,splitFlags U f b ++ heavyWidth n z,
    packedMask (heavyScan (List.finRange n) U f b).1 ++ v)

def HeavyBound (x : Tape) (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (k : ℕ) :=
  ∃ i ≤ 6177616*k, ∀ z v : Tape,
    Stops heavyGrid (.inl (.inl .start),x,[],z,v) (.inr .done,heavyOutput U f b z v) i ∧
    ∀ j d, drive heavyGrid j (.inl (.inl .start),x,[],z,v) = some d →
      j ≤ i ∧ tapeSize d ≤ z.length+v.length+24710465*k

theorem heavy_grid (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (f : Fin n → List (Mark (Fin n))) (len : ∀ c, (f c).length = (blank (ps.map viewPass)).length)
    (k : ℕ) (short : (sourceRecords ps U tab).length ≤ k)
    (h : CallBound (sourceRecords ps U tab) f k) (time : heavyTime f+5 ≤ 2*k) :
    HeavyBound (sourceRecords ps U tab) U f (blank (ps.map viewPass)) k := by
  obtain ⟨i,hi,run⟩ := h
  let x := sourceRecords ps U tab
  let cost := 3*x.length+3+1+i+1+heavyTime f
  change x.length ≤ k at short
  have cap : cost ≤ 6177616*k := by unfold cost; omega
  refine ⟨cost,cap,?_⟩
  intro z v
  have g := (run [] [] (heavyWidth n z) (packedMask U ++ v)).1
  have e := heavy_scan f U (ps.map viewPass) len [] [] z v
  simp only [List.append_nil] at g e
  have a := seq_stops (q := gridCall) (fun _ => Sum.inl (Guard.start (readStart []).1))
    (heavy_header ps U tab z v) g
  have b := seq_stops (p := headerCall) (q := heavyTable) (fun _ => HeavyPC.start) a e
  refine ⟨b,fun j d r => ?_⟩
  obtain ⟨le,size⟩ := stops_space b r
  change tapeSize d ≤ x.length+0+z.length+v.length+4*cost at size
  exact ⟨le,by omega⟩

#print axioms heavy_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
