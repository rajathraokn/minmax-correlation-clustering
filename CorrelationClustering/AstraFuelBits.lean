import CorrelationClustering.AstraScalar

namespace CorrelationClustering.Astra.Exec.Bits
open LP Cut

/-- Shift off the low bit until at most one bit remains. -/
def logTwo : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x =>
    if compareLE (k+3) 2 x 0 then
      let z := logTwo k (x/2)
      let a := adc (k+3) z.1 1 0
      (a.1,z.2+(k+3)+1+a.2)
    else (0,k+3)

theorem logTwo_spec (k x : ℕ) (h : x < 2^k) :
    (logTwo k x).1 = Nat.log 2 x ∧ (logTwo k x).2 ≤ k*(2*k+7) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [logTwo,Nat.log_of_lt (by omega : x < 2)]
  | succ k ih =>
    have two : 2 < 2^(k+3) := (show 2 < 2^2 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have cap := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ k+3))
    simp only [logTwo,compare_spec _ _ _ 0 two cap (by decide),add_zero,decide_eq_true_eq]
    split
    next yes =>
      obtain ⟨eq,le⟩ := ih (x/2) (by rw [pow_succ] at h; omega)
      have lo : Nat.log 2 (x/2) < 2^(k+3) :=
        (Nat.log_le_self _ _).trans_lt (by omega)
      rw [eq,adc_spec _ _ _ 0 lo (by omega) (by decide),Nat.log_of_one_lt_of_le (by decide : 1 < 2) yes]
      exact ⟨rfl,by dsimp; nlinarith⟩
    next no =>
      rw [Nat.log_of_lt (lt_of_not_ge no)]
      exact ⟨rfl,by dsimp; nlinarith⟩

/-- Accumulate the factorial and the power together, with no division. -/
def boundProduct (w R L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let t := boundProduct w R L i
    let a := mul w (i+1) w t.1
    let b := mul w R w a.1
    let c := mul w R w b.1
    let d := mul w L w c.1
    (d.1,t.2+a.2+b.2+c.2+d.2)

theorem boundProduct_spec {w R L : ℕ} (hr : 0 < R) (hl : 0 < L) (i : ℕ)
    (cap : i.factorial * (R^2*L)^i < 2^w) :
    (boundProduct w R L i).1 = i.factorial * (R^2*L)^i ∧
    (boundProduct w R L i).2 ≤ i * (4*(w*(w+w+1))) := by
  induction i with
  | zero => simp [boundProduct]
  | succ i ih =>
    let t := i.factorial * (R^2*L)^i
    have pos : 0 < t := by unfold t; positivity
    have eq : (i+1).factorial * (R^2*L)^(i+1) = t*(i+1)*R*R*L := by
      unfold t
      rw [Nat.factorial_succ,pow_succ]
      ring
    rw [eq] at cap ⊢
    have left {x y : ℕ} (h : x*y < 2^w) (p : 0 < y) := (Nat.le_mul_of_pos_right x p).trans_lt h
    have right {x y : ℕ} (h : x*y < 2^w) (p : 0 < x) := (Nat.le_mul_of_pos_left y p).trans_lt h
    have h₃ := left cap hl
    have h₂ := left h₃ hr
    have h₁ := left h₂ hr
    have h₀ := left h₁ (Nat.succ_pos i)
    obtain ⟨v,p⟩ := ih h₀
    change (boundProduct w R L i).1 = t at v
    obtain ⟨a,pa⟩ := mul_spec _ _ (right h₁ pos) _ _ h₀
    have r := right h₂ (by positivity)
    obtain ⟨b,pb⟩ := mul_spec _ _ r _ _ h₁
    obtain ⟨c,pc⟩ := mul_spec _ _ r _ _ h₂
    obtain ⟨d,pd⟩ := mul_spec _ _ (right cap (by positivity)) _ _ h₃
    simp only [boundProduct,v,a,b,c,d,Nat.succ_mul i]
    exact ⟨trivial,by omega⟩

def fuelWidth (m n M : ℕ) := n*n + (radiusBits m n M*2 + limit n)*n + 1

def fuelWord (w n R : ℕ) :=
  let t := boundProduct w R (limit n) n
  let z := logTwo w t.1
  let a := adc (w+13) z.1 1 0
  let b := mul (w+13) a.1 (w+13) (Cut.block n)
  (b.1,t.2+z.2+a.2+b.2)

def fuelFee (w n : ℕ) :=
  n * (4*(w*(w+w+1))) + w*(2*w+7) + (w+13) + (w+13)*((w+13)+(w+13)+1)

theorem fuelCore_spec (w n R : ℕ) (hr : 0 < R) (small : n ≤ w)
    (fits : n.factorial * (R^2 * limit n)^n < 2^w) :
    (fuelWord w n R).1 = fuel n R ∧ (fuelWord w n R).2 ≤ fuelFee w n := by
  let X := n.factorial * (R^2 * limit n)^n
  change X < 2^w at fits
  have high : Cut.block n < 2^(w+13) := by
    rw [show w+13 = 12+(w+1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.succ_le_succ small).trans_lt Nat.lt_two_pow_self)
      (by decide : 0 < 4096)
  have head : 2^w < 2^(w+13) := Nat.pow_lt_pow_right (by decide) (by omega)
  have bit : 1 < 2^(w+13) := by have : 0 < 2^w := (by positivity); omega
  have log : Nat.log 2 X < 2^w := (Nat.log_le_self _ _).trans_lt fits
  obtain ⟨v,p⟩ := boundProduct_spec (w := w) (L := limit n) hr (Nat.mul_pos (by decide) (Nat.succ_pos n)) n fits
  change (boundProduct w R (limit n) n).1 = X at v
  obtain ⟨l,q⟩ := logTwo_spec w _ fits
  obtain ⟨a,b⟩ := mul_spec (w+13) (Nat.log 2 X+1) (by omega) _ _ high
  change (fuelWord w n R).1 = Cut.block n * (Nat.log 2 X + 1) ∧ (fuelWord w n R).2 ≤ fuelFee w n
  simp only [fuelWord,v,l,adc_spec _ _ _ 0 (log.trans head) bit (by decide),add_zero,a,fuelFee]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add p q) _) b⟩

theorem fuelWord_spec (m n M : ℕ) (hm : 1 ≤ M) :
    let w := fuelWidth m n M
    let t := fuelWord w n (radiusDen m n M)
    t.1 = fuel n (radiusDen m n M) ∧ t.2 ≤ fuelFee w n := by
  intro w
  let R := radiusDen m n M
  let X := n.factorial * (R^2 * limit n)^n
  have fac : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have cap := Nat.mul_le_mul fac (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_left (radius_bits m n M hm) 2)
    (Nat.lt_two_pow_self (n := limit n)).le) n)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add] at cap
  have fits : X < 2^w := cap.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have small : n ≤ w := by
    have a : n ≤ n*n := by nlinarith
    unfold w fuelWidth
    omega
  exact fuelCore_spec w n R (radius_pos m n M hm) small fits

open Rate in
theorem fuelFee_power {m n M B k : ℕ} (big : 4096 ≤ B)
    (hm : m ≤ B^k) (hn : n ≤ B^k) (hc : M ≤ B^k) :
    fuelFee (fuelWidth m n M) n ≤ B^(13*k+48) := by
  have two : 2 ≤ B := by omega
  have constant (c : ℕ) (h : c ≤ 4096) : c ≤ B^1 := small (by omega)
  have w : fuelWidth m n M ≤ B^(6*k+18) :=
    (Nat.le_mul_of_pos_left _ (show 0 < Cut.block n by unfold Cut.block; positivity)).trans
      (Cut.fuel_power big hm hn hc)
  have one : 1 ≤ B^0 := by simp
  have prod := Rate.times hn (Rate.times (constant 4 (by decide)) (Rate.times w (Rate.plus two (Rate.plus two w w) one)))
  have lg := Rate.times w (Rate.plus two (Rate.times (constant 2 (by decide)) w) (constant 7 (by decide)))
  have y := Rate.plus two w (constant 13 (by decide))
  have fin := Rate.times y (Rate.plus two (Rate.plus two y y) one)
  exact (Rate.plus two (Rate.plus two (Rate.plus two prod lg) y) fin).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

#guard (logTwo 5 31).1 == 4 && (logTwo 6 32).1 == 5
#guard (fuelWord 1 0 2).1 == 4096
#guard (fuelWord 14 2 2).1 == fuel 2 2

#print axioms fuelFee_power
#print axioms logTwo_spec
#print axioms boundProduct_spec
#print axioms fuelWord_spec
end CorrelationClustering.Astra.Exec.Bits
