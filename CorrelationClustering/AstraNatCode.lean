import CorrelationClustering.AstraFuelBits

namespace CorrelationClustering.Astra.Exec.Bits
/-- Expressions for nonnegative integer parameters. A true gate multiplies. -/
inductive Code where
  | lit (n : ℕ)
  | gate (product : Bool) (x y : Code)

namespace Code
instance : Add Code := ⟨gate false⟩
instance : Mul Code := ⟨gate true⟩

def val : Code → ℕ
  | lit n => n
  | gate b x y => if b then x.val*y.val else x.val+y.val

/-- An analysis bound only. No padding to this size is needed at runtime. -/
def mass : Code → ℕ
  | lit n => n+1
  | gate _ x y => x.mass+y.mass+1

def run : Code → ℕ × ℕ
  | lit n => (n,0)
  | gate b x y =>
    let a := x.run
    let d := y.run
    let w := max a.1.size d.1.size
    let t := if b then mul w d.1 w a.1 else adc w a.1 d.1 0
    (t.1,a.2+d.2+(t.2+w+w+1))

def fee (w : ℕ) := w*(w+w+1)+w+w+1

theorem digits (e : Code) : e.val < 2^e.mass := by
  induction e with
  | lit n =>
    exact (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
  | gate b x y hx hy =>
    have a := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ y.mass))
    have c := hy.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ x.mass))
    simp only [val,mass,pow_succ]
    split
    · have h := Nat.mul_lt_mul'' hx hy
      rw [← pow_add] at h
      omega
    · omega

theorem run_spec (e : Code) {w : ℕ} (h : e.mass ≤ w) :
    e.run.1 = e.val ∧ e.run.2 ≤ e.mass * fee w := by
  induction e with
  | lit n => exact ⟨rfl,Nat.zero_le _⟩
  | gate b x y ih jh =>
    rw [mass] at h
    obtain ⟨u,cu⟩ := ih (by omega)
    obtain ⟨v,cv⟩ := jh (by omega)
    let k := max x.val.size y.val.size
    have le : k ≤ w := max_le ((Nat.size_le.mpr x.digits).trans (by omega))
      ((Nat.size_le.mpr y.digits).trans (by omega))
    have hx : x.val < 2^k := Nat.size_le.mp (le_max_left _ _)
    have hy : y.val < 2^k := Nat.size_le.mp (le_max_right _ _)
    have paid : k*(k+k+1)+k+k+1 ≤ fee w := by unfold fee; gcongr
    have add : k ≤ k*(k+k+1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [run,u,v,val,mass,Nat.succ_mul,Nat.add_mul]
    unfold k at hx hy
    cases b
    · simp only [Bool.false_eq_true,if_false,adc_spec _ _ _ 0 hx hy (by decide),add_zero]
      exact ⟨trivial,Nat.add_le_add (Nat.add_le_add cu cv)
        ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right add _) _) _).trans paid)⟩
    · obtain ⟨eq,leq⟩ := mul_spec _ _ hy _ _ hx
      simp only [if_true,eq]
      exact ⟨trivial,Nat.add_le_add (Nat.add_le_add cu cv)
        ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right leq _) _) _).trans paid)⟩

def power (x : Code) : ℕ → Code
  | 0 => lit 1
  | n+1 => power x n * x

def fact : ℕ → Code
  | 0 => lit 1
  | n+1 => lit (n+1) * fact n

@[simp] theorem eval_add (x y : Code) : (x+y).val = x.val+y.val := rfl
@[simp] theorem eval_mul (x y : Code) : (x*y).val = x.val*y.val := rfl
@[simp] theorem eval_lit (n : ℕ) : (lit n).val = n := rfl

@[simp] theorem eval_power (x : Code) (n : ℕ) : (power x n).val = x.val^n := by
  induction n <;> simp [power, *,pow_succ]

@[simp] theorem eval_fact (n : ℕ) : (fact n).val = n.factorial := by
  induction n <;> simp [fact, *,Nat.factorial_succ]

theorem mass_power (x : Code) (n : ℕ) : (power x n).mass = 2+n*(x.mass+1) := by
  induction n with
  | zero => simp [power,mass]
  | succ n ih =>
    change (power x n).mass+x.mass+1 = _
    rw [Nat.succ_mul,ih]
    omega

theorem mass_fact (n : ℕ) : (fact n).mass ≤ (n+2)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (n+1+1)+(fact n).mass+1 ≤ _
    nlinarith

#print axioms run_spec
#print axioms mass_power
#print axioms mass_fact
end Code
end CorrelationClustering.Astra.Exec.Bits
