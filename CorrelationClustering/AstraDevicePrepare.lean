import CorrelationClustering.AstraDeviceShared

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev PrepPC := Sum (Sum (Sum CountPC StencilPC) SpoolPC) RepeatPC
def stagePrep : Table PrepPC :=
  seqTable (seqTable countMasks spool (fun _ => SpoolPC.start)) repeatTable (fun _ => RepeatPC.start)

def prepStart : PrepPC := .inl (.inl (.inl .start))

def prepArgs (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) : Four Tape :=
  (unary n,protect (packedMask p.2).reverse (sharedRows p tab),wordBits (some c),packedMask U)

def prepCost (n w l : ℕ) :=
  countCost n w+1+stencilCost n n+1+spoolCost n w l+1+repeatCost n

/-- A single copy of each mask and the common block suffices. There
are no precomputed vertex streams or centre-specific child sentinels. -/
theorem prepare_stage (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :
    Stops stagePrep (prepStart,prepArgs p U c tab) (.inr .done,stageFeed p U c tab)
      (prepCost n (labelWidth n) (sharedRows p tab).length) := by
  let x := packedMask p.2
  let t := sharedRows p tab
  let u := packedMask U
  have a := stencil_count c x t u
  have b := spool_run p.2 c (passCopies n x) t u
  have d := repeat_run u (passCopies n x) (spoolOut p.2 c t)
  have lx : x.length = n := by simp [x,packedMask]
  have lu : u.length = n := by simp [u,packedMask]
  rw [lx] at a
  rw [lu] at d
  rw [shared_stage]
  exact seq_stops (q := repeatTable) (fun _ => RepeatPC.start)
    (seq_stops (q := spool) (fun _ => SpoolPC.start) a b) d

#print axioms prepare_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem prepare_cap {n w l : ℕ} (hn : 0 < n) (hw : w ≤ n+1) (hl : l ≤ 16*(n+2)^3) :
    prepCost n w l ≤ 2*passBudget n := by
  apply le_trans (b := prepCost n (n+1) (16*(n+2)^3))
  · unfold prepCost countCost spoolCost
    gcongr
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold prepCost countCost spoolCost repeatCost stencilCost passBudget
    rw [Nat.succ_eq_add_one]
    ring_nf
    omega

#print axioms prepare_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prepare_time (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n)
    (len : tab.length ≤ n) :
    ∃ k ≤ 2*passBudget n,
      Stops stagePrep (prepStart,prepArgs p U c tab) (.inr .done,stageFeed p U c tab) k := by
  exact ⟨_,prepare_cap (Nat.zero_lt_of_lt c.isLt) (Nat.size_le.mpr Nat.lt_two_pow_self)
    (shared_length p U tab len c),prepare_stage p U c tab⟩

#print axioms prepare_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prepare_size (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n)
    (len : tab.length ≤ n) :
    tapeSize (prepStart,prepArgs p U c tab) ≤ 18*(n+2)^3 := by
  have h := shared_length p U tab len c
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [tapeSize,prepArgs,protect_length,List.length_reverse,unary,List.length_replicate,
    wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms prepare_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
