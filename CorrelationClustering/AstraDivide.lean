import CorrelationClustering.AstraBits

namespace CorrelationClustering.Astra.Exec.Bits

/-- Subtract one bit and the incoming borrow at each position. -/
def subBits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, x, y, b =>
    let u := 2+x%2-(y%2+b)
    2 * subBits k (x/2) (y/2) (1-u/2) + u%2

theorem subBits_spec (k x y b : ℕ) (hx : x < 2^k) (hb : b ≤ 1) (le : y+b ≤ x) :
    subBits k x y b = x-(y+b) := by
  induction k generalizing x y b with
  | zero => rw [subBits]; simp only [pow_zero] at hx; omega
  | succ k ih =>
    rw [pow_succ] at hx
    rw [subBits]
    rw [ih _ _ _ (by omega) (by omega) (by omega)]
    omega

/-- Read the dividend from the high end. The temporary remainder can
occupy one extra bit. Charge a comparison, subtraction and two new digits. -/
def divide (w y : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0,0,0)
  | k+1, x =>
    let z := divide w y k (x/2)
    let t := 2*z.2.1 + x%2
    let take := compareLE (w+1) y t 0
    (2*z.1 + (if take then 1 else 0),subBits (w+1) t (if take then y else 0) 0,
      z.2.2 + (2*(w+1)+2))

theorem digit_spec (x y : ℕ) (pos : 0 < y) :
    let t := 2*(x/2%y) + x%2
    x/y = 2*(x/2/y) + (if y ≤ t then 1 else 0) ∧
    x%y = t - (if y ≤ t then y else 0) := by
  intro t
  rw [Nat.div_mod_unique pos]
  have less := Nat.mod_lt (x/2) pos
  have eq := Nat.mod_add_div (x/2) y
  have hi : t < 2*y := by unfold t; omega
  have sum : t + y*(2*(x/2/y)) = x := by
    rw [mul_left_comm y 2]
    unfold t
    omega
  rw [mul_add]
  split <;> simp only [mul_one,mul_zero] <;> omega

theorem divide_spec (w y : ℕ) (hy : y < 2^w) (pos : 0 < y) (k x : ℕ) (hx : x < 2^k) :
    divide w y k x = (x/y,x%y,k*(2*(w+1)+2)) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [divide,show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    let t := 2*(x/2%y) + x%2
    have cap : t < 2^(w+1) := by unfold t; rw [pow_succ]; have := Nat.mod_lt (x/2) pos; omega
    have ycap : y < 2^(w+1) := by rw [pow_succ]; omega
    have cmp : compareLE (w+1) y t 0 = decide (y ≤ t) := compare_spec _ _ _ _ ycap cap (by decide)
    have sub : subBits (w+1) t (if y ≤ t then y else 0) 0 = t - (if y ≤ t then y else 0) :=
      subBits_spec _ _ _ _ cap (by decide) (by split <;> omega)
    obtain ⟨q,r⟩ := digit_spec x y pos
    unfold t at cmp sub
    simp only [divide,ih (x/2) (by omega),cmp,decide_eq_true_eq,sub,Nat.succ_mul k]
    exact Prod.ext q.symm (Prod.ext r.symm rfl)

#print axioms subBits_spec
#print axioms divide_spec

/-- The second Euclidean remainder is below half the previous bound. -/
theorem half_step (k y r : ℕ) (h : y < 2^(k+1)) (pos : 0 < r) (lt : r < y) :
    y % r < 2^k := by
  by_cases small : r ≤ 2^k
  · exact (Nat.mod_lt _ pos).trans_le small
  rw [pow_succ] at h
  rw [Nat.mod_eq_sub_mod lt.le,Nat.mod_eq_of_lt (by omega)]
  omega

def passFee (w : ℕ) := w + w*(2*(w+1)+2)

/-- Use two divisions per round to make the recursion depth linear in
the word length. Test each divisor against zero before dividing. -/
def euclid (w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, _ => (x,0)
  | k+1, x, y =>
    if compareLE w y 0 0 then (x,w) else
    let a := divide w y w x
    if compareLE w a.2.1 0 0 then (y,w+a.2.2+w) else
    let b := divide w a.2.1 w y
    let z := euclid w k a.2.1 b.2.1
    (z.1,(w+a.2.2)+(w+b.2.2)+z.2)

theorem euclid_spec (w k x y : ℕ) (hx : x < 2^w) (hy : y < 2^w) (bound : y < 2^k) :
    (euclid w k x y).1 = x.gcd y ∧ (euclid w k x y).2 ≤ k * (passFee w + passFee w) := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero] at bound
    simp [euclid,show y = 0 by omega]
  | succ k ih =>
    have zero : 0 < 2^w := by positivity
    have le : w ≤ passFee w := Nat.le_add_right _ _
    rw [euclid,Nat.succ_mul,compare_spec w y 0 0 hy zero (by decide)]
    by_cases h : y = 0
    · subst y; simp only [Nat.gcd_zero_right,zero_add,le_refl,decide_true,ite_true]; exact ⟨trivial,by omega⟩
    have pos : 0 < y := Nat.pos_of_ne_zero h
    have lt := Nat.mod_lt x pos
    have sm := lt.trans hy
    have eq : x.gcd y = y.gcd (x%y) := by
      rw [Nat.gcd_comm x y,Nat.gcd_rec y x,Nat.gcd_comm (x%y) y]
    simp only [add_zero,Nat.le_zero,decide_eq_true_eq,h,ite_false,divide_spec w y hy pos w x hx,
      compare_spec w (x%y) 0 0 sm zero (by decide),eq]
    by_cases r : x%y = 0
    · simp only [r,ite_true,Nat.gcd_zero_right]
      refine ⟨trivial,?_⟩
      unfold passFee at *
      omega
    have rp := Nat.pos_of_ne_zero r
    obtain ⟨ans,cost⟩ := ih (x%y) (y%(x%y)) sm ((Nat.mod_lt _ rp).trans sm)
      (half_step _ _ _ bound rp lt)
    have next : y.gcd (x%y) = (x%y).gcd (y%(x%y)) := by
      rw [Nat.gcd_comm y (x%y),Nat.gcd_rec (x%y) y,Nat.gcd_comm (y%(x%y)) (x%y)]
    simp only [r,ite_false,divide_spec w (x%y) sm rp w y hy,ans,next]
    exact ⟨trivial,by unfold passFee at *; omega⟩

#print axioms euclid_spec

/-- Reduce the two magnitudes. The sign is carried separately. -/
def reducePair (w u d : ℕ) :=
  let g := euclid w w u d
  let a := divide w g.1 w u
  let b := divide w g.1 w d
  (a.1,b.1,g.2+a.2.2+b.2.2)

def reduceFee (w : ℕ) := w*(passFee w + passFee w) + 2*(w*(2*(w+1)+2))

theorem reducePair_spec (w : ℕ) (u d : ℤ) (x : ℚ) (hd : d ≠ 0)
    (hu : u.natAbs < 2^w) (hD : d.natAbs < 2^w) (e : x = Rat.divInt u d) :
    let z := reducePair w u.natAbs d.natAbs
    z.1 = x.num.natAbs ∧ z.2.1 = x.den ∧ z.2.2 ≤ reduceFee w := by
  obtain ⟨k,a,c⟩ := Rat.num_den_mk hd e
  have den : d.natAbs = k.natAbs * x.den := by simpa [Int.natAbs_mul] using congrArg Int.natAbs c
  have num : u.natAbs = k.natAbs * x.num.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs a
  have pos : 0 < k.natAbs := Nat.pos_of_mul_pos_right (den ▸ Int.natAbs_pos.mpr hd)
  have size := (Nat.le_mul_of_pos_right k.natAbs x.den_pos).trans_lt (den ▸ hD)
  obtain ⟨eq,cost⟩ := euclid_spec w w _ _ hu hD hD
  have g : (euclid w w u.natAbs d.natAbs).1 = k.natAbs := by
    rw [eq,num,den,Nat.gcd_mul_left,x.reduced.gcd_eq_one,mul_one]
  simp only [reducePair,g,divide_spec w _ size pos w _ hu,divide_spec w _ size pos w _ hD]
  refine ⟨?_,?_,?_⟩
  · rw [num,Nat.mul_div_cancel_left _ pos]
  · rw [den,Nat.mul_div_cancel_left _ pos]
  · unfold reduceFee; omega

#print axioms reducePair_spec
#guard subBits 8 128 1 0 == 127
#guard divide 8 17 8 255 == (15,0,160)
#guard divide 8 18 8 255 == (14,3,160)
#guard (euclid 8 8 233 144).1 == 1
#guard (euclid 8 8 144 0).1 == 144
#guard (euclid 8 8 0 0).1 == 0
#guard (reducePair 8 144 96).1 == 3 && (reducePair 8 144 96).2.1 == 2
#guard (reducePair 8 0 96).2.1 == 1
end CorrelationClustering.Astra.Exec.Bits
