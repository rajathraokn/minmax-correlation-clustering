import CorrelationClustering.AstraDeviceJoinMark
import CorrelationClustering.AstraDeviceMark

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def entryKeys (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) :=
  (fitTab (List.nodup_finRange n) (retainEntry (List.finRange n) U p tab) (fun v => (none,v))).1

theorem entry_keys (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    sourceValue (entryKeys p U tab).val c = (retainEntry (List.finRange n) U p tab c).1 := by
  exact congrArg Prod.fst (fetch_map ((none,c),0) (retainEntry (List.finRange n) U p tab)
    (List.finRange n) c (List.mem_finRange c))

#print axioms entry_keys
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem cell_cap (n : ℕ) :
    2+1+(3*(labelWidth n+labelWidth n)+4)+1+cellCap n ≤ 126*(n+2)^3 := by
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold cellCap
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms cell_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def recordAndJoin := seqTable (guardTable recordEntry) glue (fun _ => GluePC.start)
def recordCell := seqTable recordAndJoin lookup (fun _ => Phase.seek)

def markInput (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :=
  let keys := entryKeys p U tab
  let src := liftCfg (fun q => Sum.inl (β := EndPC) (Sum.inl (β := ReadChildPC) q))
    (recordInput p U c tab)
  liftCfg (fun q => Sum.inl (β := Phase) (Sum.inl (β := GluePC) q))
    (boxed ([],markTape p.2 keys,[],[]) src)

def MarkTrace (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (k : ℕ) :=
  let keys := entryKeys p U tab
  let x := sourceValue keys.val c
  ∃ flag, Stops recordCell (markInput p U c tab)
    (.inr (.halt flag),markBits x,markTape p.2 keys,[],[]) k ∧
    (if flag then some x else none) = (retainCell (List.finRange n) p.2 keys c).1

/-- The active-key table is supplied below the second input frame.
The lookup restores the table and returns the option tag in control. -/
theorem mark_run (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n)
    {k : ℕ} (h : RecordTrace p U c tab k) :
    ∃ i ≤ 5*k+126*(n+2)^3, MarkTrace p U c tab i := by
  let keys := entryKeys p U tab
  let x := sourceValue keys.val c
  let t := markTape p.2 keys
  unfold RecordTrace at h
  dsimp only at h
  rw [← entry_keys] at h
  have a := boxed_stops ([],t,[],[]) h
  have b := join_mark (wordBits x.1) (wordBits (some x.2)) t
  have ab := seq_stops (q := glue) (fun _ => GluePC.start) a b
  obtain ⟨j,bj,f,g,eq⟩ := mark_cell p.2 keys c
  have run := seq_stops (q := lookup) (fun _ => Phase.seek) ab g
  refine ⟨_,?_,f,run,eq⟩
  simp only [wordBits,field_length]
  have bound := cell_cap n
  omega

#print axioms mark_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
