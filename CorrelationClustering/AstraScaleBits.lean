import CorrelationClustering.AstraCramer

namespace CorrelationClustering.Astra.Exec.Bits
open LP

/-- Drop pairs of low bits. Emit a single power of two by shifting on
each return. The three extra places let the comparator hold four. -/
def power4 : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | k+1, n =>
    if compareLE (k+4) 4 n 0 then
      let z := power4 k (n/4)
      (2*z.1,z.2+(k+4)+3)
    else (1,k+4)

theorem power4_spec (k n : ℕ) (h : n < 2^k) :
    (power4 k n).1 = 2^Nat.log 4 n ∧ (power4 k n).2 ≤ k*(k+6) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [power4,Nat.log_of_lt (by omega : n < 4)]
  | succ k ih =>
    have four : 4 < 2^(k+4) := (show 4 < 2^3 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have cap := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ k+4))
    simp only [power4,compare_spec _ _ _ 0 four cap (by decide),add_zero,decide_eq_true_eq]
    split
    next yes =>
      obtain ⟨eq,le⟩ := ih (n/4) (by rw [pow_succ] at h; omega)
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 4) yes,pow_succ']
      exact ⟨congrArg (2*·) eq,by dsimp; nlinarith⟩
    next no =>
      rw [Nat.log_of_lt (lt_of_not_ge no),pow_zero]
      exact ⟨rfl,by dsimp; nlinarith⟩

def rescale (b : ℕ) (x : Fraction) : Output :=
  let u := power4 (b+1) x.2
  let v := power4 (b+1) x.1.natAbs
  let y := canonical (b+2) u.1 (2*v.1)
  (y.1,u.2+v.2+1+y.2)

def scaleFee (b : ℕ) :=
  2*((b+1)*(b+1+6))+1 + (b+2+1+reduceFee (b+2))

theorem rescale_spec {b : ℕ} {x : ℚ} (h : Width b x) :
    (rescale b (word x)).1 = word (Cut.factor x) ∧ (rescale b (word x)).2 ≤ scaleFee b := by
  have log (m : ℕ) (hm : m ≤ 2^b) : Nat.log 4 m ≤ b :=
    (Nat.log_monotone (b := 4) (hm.trans (Nat.pow_le_pow_left (by decide) b))).trans
      (Nat.log_pow (by decide : 1 < 4) b).le
  obtain ⟨a,ca⟩ := power4_spec (b+1) x.den
    (h.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  obtain ⟨d,cd⟩ := power4_spec (b+1) x.num.natAbs (fit_word h).1
  let u : ℤ := ((2^Nat.log 4 x.den : ℕ) : ℤ)
  let v : ℤ := 2*((2^Nat.log 4 x.num.natAbs : ℕ) : ℤ)
  have hu : u.natAbs < 2^(b+2) := by
    unfold u; rw [Int.natAbs_natCast]
    exact Nat.pow_lt_pow_right (by decide) (by have := log _ h.2; omega)
  have hv : v.natAbs < 2^(b+2) := by
    unfold v
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2 : ℤ).natAbs = 2 by rfl,← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by have := log _ h.1; omega)
  have e : Rat.divInt u v = Cut.factor x := by
    rw [Rat.divInt_eq_div,Cut.factor,pow_succ']
    unfold u v
    push_cast
    rfl
  obtain ⟨eq,le⟩ := canonical_spec _ u v hu hv
  rw [e] at eq
  simp only [rescale,word,a,d]
  exact ⟨eq,Nat.add_le_add (by omega) le⟩

#print axioms rescale_spec
#guard (rescale 5 (1,16)).1 == (2,1)
#guard (rescale 5 (16,1)).1 == (1,8)
#guard (rescale 5 (0,1)).1 == (1,2)
end CorrelationClustering.Astra.Exec.Bits
