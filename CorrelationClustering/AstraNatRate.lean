import CorrelationClustering.AstraNatCode

namespace CorrelationClustering.Astra.Exec.Bits.Code
variable {H k j n : ℕ} {x y : Code}

structure Fits (H : ℕ) (x : Code) (k : ℕ) : Prop where
  big : 2 ≤ H
  le : x.mass ≤ H^k

theorem leaf (h : 2 ≤ H) (hn : n ≤ H) : Fits H (lit n) 2 :=
  ⟨h,by change n+1 ≤ H^2; nlinarith⟩

theorem factorial (h : 2 ≤ H) (hn : n ≤ H) : Fits H (fact n) 4 := by
  have a : n+2 ≤ H^2 := by nlinarith
  exact ⟨h,(mass_fact n).trans ((Nat.pow_le_pow_left a 2).trans_eq (pow_mul H 2 2).symm)⟩

namespace Fits

theorem widen (h : Fits H x k) (p : k ≤ j) : Fits H x j :=
  ⟨h.big,h.le.trans (Nat.pow_le_pow_right (by have := h.big; omega) p)⟩

theorem join (a : Fits H x k) (b : Fits H y j) (t : Bool) :
    Fits H (gate t x y) (max k j + 2) := by
  have one : 1 ≤ H^0 := by simp
  have bound := Rate.plus a.big (Rate.plus a.big a.le b.le) one
  exact ⟨a.big,bound.trans (Nat.pow_le_pow_right (by have := a.big; omega) (by omega))⟩

theorem add (a : Fits H x k) (b : Fits H y j) : Fits H (x+y) (max k j+2) :=
  a.join b false

theorem mul (a : Fits H x k) (b : Fits H y j) : Fits H (x*y) (max k j+2) :=
  a.join b true

theorem pow (a : Fits H x k) (hn : n ≤ H) : Fits H (power x n) (k+3) := by
  have one : 1 ≤ H^0 := by simp
  have h := a.big
  have bound := Rate.plus h (Rate.small h) (Rate.times (Rate.small hn) (Rate.plus h a.le one))
  refine ⟨h,?_⟩
  rw [mass_power]
  exact bound.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem cost (a : Fits H x k) :
    x.run.1 = x.val ∧ x.run.2 ≤ H^(3*k+6) := by
  have h := a.big
  have one : 1 ≤ H^0 := by simp
  have w : H^k ≤ H^k := le_rfl
  have fee_le := Rate.plus h (Rate.plus h (Rate.plus h
    (Rate.times w (Rate.plus h (Rate.plus h w w) one)) w) w) one
  obtain ⟨v,p⟩ := run_spec x a.le
  exact ⟨v,p.trans ((Rate.times a.le fee_le).trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩

#print axioms cost
end Fits
end CorrelationClustering.Astra.Exec.Bits.Code
