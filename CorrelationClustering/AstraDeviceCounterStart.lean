import CorrelationClustering.AstraDeviceCounterFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def counterInput (ps : List (GridPass n)) (U : Finset (Fin n)) (t x v : Tape) : Four Tape :=
  (unary n,unary ps.length ++ (false::seriesFeed centreEnc ps
    (protect (packedMask U).reverse (false::t))),x,v)

theorem counter_input (ps : List (GridPass n)) (U : Finset (Fin n))
    (t x v : Tape) (len : x.length = labelWidth n) :
    Stops counterFeed (.inl (.inr false),counterInput ps U t x v)
      (.inr .done,centreInput ps U t x v) (counterFeedCost ps.length n (labelWidth n)) := by
  have h := counter_feed ps.length n x
    (seriesFeed centreEnc ps (protect (packedMask U).reverse (false::t))) v
  rw [len,counter_words] at h
  exact h

#print axioms counter_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def counterStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :=
  counterInput ps U (false::protect (maskRemainder U w) (scaleTape Z))
    (wordBits (n := n) none) (protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem counter_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :
    Stops counterFeed (.inl (.inr false),counterStart read Z ps U w)
      (.inr .done,centreStart read Z ps U w) (counterFeedCost ps.length n (labelWidth n)) := by
  exact counter_input ps U _ (wordBits (n := n) none) _ (field_length _ _)

#print axioms counter_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem counter_charge (hn : 0 < n) (ps : List (GridPass n)) (K : ℕ)
    (cap : K = passBudget n * ps.length) (pos : passBudget n ≤ K) :
    counterFeedCost ps.length n (labelWidth n)+1 ≤ 2*K := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have a : counterCycleCost n (labelWidth n)+2 ≤ passBudget n := by
    unfold counterCycleCost countCost
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have l : ps.length*(counterCycleCost n (labelWidth n)+2) ≤ K := by
    rw [cap,Nat.mul_comm (passBudget n)]
    exact Nat.mul_le_mul_left _ a
  have e : n+4 ≤ passBudget n := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  unfold counterFeedCost
  omega

#print axioms counter_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
