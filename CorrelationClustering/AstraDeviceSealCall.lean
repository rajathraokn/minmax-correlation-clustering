import CorrelationClustering.AstraDeviceSeal

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

abbrev SealedPC := Sum ActiveCellPC SealPC
def sealNext : ActiveCellPC → SealPC
  | .inr (.inr (.halt b)) => .clear b
  | _ => .clear false

def sealedCell : Table SealedPC := seqTable activeCell sealTable sealNext
def sealedStart : SealedPC := .inl (.inl (.inr .next))

def SealedTrace (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (k : ℕ) :=
  Stops sealedCell (sealedStart,stageFeed p U c tab)
    (.inr .done,sealBits (retainedMark p U tab c),[],[],[]) k

theorem seal_call {p : GridPass n} {U : Finset (Fin n)} {c : Fin n} {tab : RetainTable n}
    {j : ℕ} (h : ActiveCellTrace p U c tab j) :
    ∃ k ≤ j + 126*(n+2)^3, SealedTrace p U c tab k := by
  obtain ⟨b,run,eq⟩ := h
  let keys := entryKeys p U tab
  obtain ⟨k,bk,r⟩ := seal_run b (sourceValue keys.val c) (markTape p.2 keys)
  rw [eq] at r
  have cap := seal_bound p.2 keys
  exact ⟨j+1+k,by omega,seq_stops (q := sealTable) sealNext run r⟩

#print axioms seal_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem feed_base {α : Type} (s : α → Four Tape) (k : α → Bool)
    (cs : List α) (x z u : Tape) : (gatherFeed s k cs x z u).2.1 = [false] := by
  induction cs generalizing x z u with
  | nil => rfl
  | cons c cs ih => rw [gatherFeed]; exact ih _ _ _

#print axioms feed_base
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sealTime (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) (k : ℕ) :=
  gatherCost (stageFeed p U c tab) k (sealBits (retainedMark p U tab c)) []

theorem seal_time (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) (k : ℕ) :
    sealTime p U tab c k ≤ 5*k + 126*(n+2)^3 := by
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have base : (stageFeed p U c tab).2.1 = [false] := feed_base _ _ _ _ _ _
  unfold sealTime gatherCost
  rw [base]
  cases retainedMark p U tab c <;>
    simp only [sealBits,markBits,List.length_append,wordBits,field_length,List.length_cons,
      List.length_nil] <;> nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms seal_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
