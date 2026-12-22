import Polylog.BufferWord
import Polylog.BatchPage

namespace Polylog.Fund.Compute.Good
open Work Shared Sheet Packed
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k q : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (good : Good G b k L) (input : Units.InputHeight G q)
    (full : G.verts = Finset.univ) (budget : k ≤ Units.hi G)
    (path : Track G b k L x a r u)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

include good input full budget path

theorem buffer_bits :
    let A := chooseScale G.verts.card b
    let n := Fintype.card V
    (bufferWord u.snapshot.saved).length ≤
      bufferLimit n A.fuel (tapeBits A n (Units.endDigits G q)) :=
  buffer_length (good.tape_bits input full budget path)
    (path.supported.loaded.1.trans good.length_lt.le)

theorem batch_bits {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j) :
    let A := chooseScale G.verts.card b
    let S := u.data.raw A r j
    let B := S.batch (base u.ready j) (u.ready.scene j live)
    let n := Fintype.card V
    (batchWord B).length ≤
      (A.fuel+1)*(2*answerLimit (n^4) (outputBits A n (Units.endDigits G q))+2) := by
  let S := u.data.raw (chooseScale G.verts.card b) r j
  have h := batch_length (axes V) S.N (good.raw_bits input full budget path live)
  rw [axes_length] at h
  have le : S.N ≤ u.data.tape.N := Nat.sub_le ..
  exact h.trans (Nat.mul_le_mul_right _
    (Nat.succ_le_succ (le.trans (path.supported.loaded.1.trans good.length_lt.le))))

end Polylog.Fund.Compute.Good
