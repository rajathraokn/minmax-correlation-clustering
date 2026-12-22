import Polylog.HistoryBits

namespace Polylog.Fund
open Exact Work Shared Shared.LP Finset Motion
variable {V I : Type} {k d : ℕ}

structure Tape.Bounded (k : ℕ) (t : Tape V) : Prop where
  point : ∀ i p, NumBits k (t.f i p)
  price : ∀ i, NumBits k (t.clock i)
  error : NumBits k t.error

theorem Tape.Bounded.cut {t : Tape V} (h : t.Bounded k) (s : ℕ) :
    (t.cut s).Bounded k :=
  ⟨fun i => h.point (s+i),fun i => h.price (s+i),h.error⟩

theorem Tape.Bounded.restrict {t : Tape V} (h : t.Bounded k)
    (sets : ℕ → Finset V) (f : ℕ → ℕ) (n : ℕ) :
    (Tape.restrict sets t f n).Bounded k :=
  ⟨fun i => h.point (f i),fun i => h.price (f i),h.error⟩

namespace Compute.Good

def clockBits (d k : ℕ) := 1+d*(k+1)
def errorBits (A : Scale) (d : ℕ) := 2+(d+2*(A.L*(A.ν+157)))
def axesBound (n : ℕ) := n*n+n*((n*n)*n)

def tapeBits (A : Scale) (n e : ℕ) :=
  let k := outputBits A n e
  k + clockBits (axesBound n) k + errorBits A (axesBound n)

theorem clock_bound [Fintype I] {a : Answer I} (ht : AnswerFits k a)
    (S : Finset I) (le : Fintype.card I ≤ d) :
    NumBits (clockBits d k) (Grid.value S (result a).2) :=
  (ht.clock S).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_le_univ S).trans le)) _)

theorem error_bound {A : Scale} (valid : A.Valid) (U : Stream I) (grid : U.m = A.meshSize)
    (size : U.d ≤ d) : NumBits (errorBits A d) U.error := by
  have four : NumBits 2 4 := by
    simpa using OAI.MetricKMedianRecovery.RationalHeight.natCast 4 2 (by decide)
  have dim := OAI.MetricKMedianRecovery.RationalHeight.natCast U.d d
    (size.trans Nat.lt_two_pow_self.le)
  have mesh := OAI.MetricKMedianRecovery.RationalHeight.natCast _ _ valid.mesh_digits
  change NumBits _ (4*((U.d:ℚ)*(1/(U.m:ℚ))^2))
  rw [one_div,grid]
  exact four.mul (dim.mul (mesh.inv.pow 2))

theorem tape_bound {A : Scale} {e n : ℕ} (t : Tape V)
    (x : ∀ i p, NumBits (outputBits A n e) (t.f i p))
    (c : ∀ i, NumBits (clockBits (axesBound n) (outputBits A n e)) (t.clock i))
    (η : NumBits (errorBits A (axesBound n)) t.error) :
    t.Bounded (tapeBits A n e) := by
  unfold tapeBits
  exact ⟨fun i p => (x i p).mono ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),
    fun i => (c i).mono ((Nat.le_add_left ..).trans (Nat.le_add_right ..)),
    η.mono (Nat.le_add_left ..)⟩

end Compute.Good
end Polylog.Fund
