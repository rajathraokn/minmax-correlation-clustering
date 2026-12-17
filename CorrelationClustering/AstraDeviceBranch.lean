import CorrelationClustering.AstraDeviceUnframe

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

abbrev RawPC := Sum LoadPC (Sum CountPC (Sum CopyPC (Sum BatchPC (Option Bool))))
abbrev NextPC := Option (Sum DropPC RawPC)
abbrev BranchPC := Sum (Guard RawPC) NextPC

def rawExit (b : Bool) : RawPC := .inr (.inr (.inr (.inr (some b))))

def chooseCall : Guard RawPC → NextPC
  | .done (.inr (.inr (.inr (.inr (some true))))) => some (.inl .mask)
  | _ => none

def secondCall := seqTable dropFrames rawClass (fun _ => Sum.inl LoadPC.start)
def branchClass : Table BranchPC :=
  seqTable (guardTable rawClass) (optionalCall secondCall) chooseCall

/-- Only the nonemptiness bit controls the jump. On a miss the second
input survives untouched beneath the frames of the first output. -/
theorem skip_call {a : Config RawPC} {x y : Tape} {k : ℕ}
    (h : Stops rawClass a (rawExit false,x,y,[],[]) k) (s : Four Tape) :
    Stops branchClass (liftCfg Sum.inl (boxed s a))
      (.inr none,zip4 protect (x,y,[],[]) s) (5*k+2+1) := by
  have skip : Stops (optionalCall secondCall) (none,zip4 protect (x,y,[],[]) s)
      (none,zip4 protect (x,y,[],[]) s) 0 := ⟨rfl,rfl⟩
  exact seq_stops (q := optionalCall secondCall) chooseCall (boxed_stops s h) skip

#print axioms skip_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem take_call {a b : Config RawPC} {x y : Tape} {k l : ℕ}
    (h : Stops rawClass a (rawExit true,x,y,[],[]) k) (s : Four Tape)
    (g : Stops rawClass (.inl .start,s) b l) :
    Stops branchClass (liftCfg Sum.inl (boxed s a))
      (.inr (some (.inr b.1)),b.2) (5*k+2+1+(2*x.length+1+(2*y.length+1)+1+l)) := by
  have j := seq_stops (q := rawClass) (fun _ => Sum.inl LoadPC.start) (drop_frames x y s) g
  exact seq_stops (q := optionalCall secondCall) chooseCall (boxed_stops s h) (optional_stops j)

#print axioms take_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem branch_cap (n w : ℕ) (hw : w ≤ n+1) :
    5*(63*(n+2)^3)+2+1 +
      (2*n+1+(2*(2*(n*(2*w+1)+1+w)+1)+1)+1+63*(n+2)^3) ≤ 400*(n+2)^3 := by
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms branch_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
