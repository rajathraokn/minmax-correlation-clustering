import CorrelationClustering.AstraSignedBits

namespace CorrelationClustering.Astra.Exec.Bits

abbrev Fraction := ℤ × ℕ
abbrev Output := Fraction × ℕ

def scaledProduct (w : ℕ) (u v d e : ℤ) : Output :=
  let a := product w u v
  let b := product w d e
  let t := canonical (w+w) a.1 b.1
  (t.1,a.2+b.2+t.2)

def productFee (w : ℕ) := mulFee w + mulFee w + (w+w+1+reduceFee (w+w))

theorem fits {w : ℕ} {u v : ℤ} (hu : u.natAbs < 2^w) (hv : v.natAbs < 2^w) :
    (u*v).natAbs < 2^(w+w) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hu hv.le (by positivity)

theorem scaledProduct_spec (w : ℕ) (u v d e : ℤ) (hu : u.natAbs < 2^w) (hv : v.natAbs < 2^w)
    (hd : d.natAbs < 2^w) (he : e.natAbs < 2^w) :
    (scaledProduct w u v d e).1 = word (Rat.divInt (u*v) (d*e)) ∧
    (scaledProduct w u v d e).2 ≤ productFee w := by
  obtain ⟨eq,a⟩ := product_spec _ _ _ hu hv
  obtain ⟨eq',b⟩ := product_spec _ _ _ hd he
  obtain ⟨ans,c⟩ := canonical_spec _ _ _ (fits hu hv) (fits hd he)
  simp only [scaledProduct,eq,eq',ans]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add a b) c⟩

def times (w : ℕ) (x y : Fraction) := scaledProduct w x.1 y.1 x.2 y.2
def ratio (w : ℕ) (x y : Fraction) := scaledProduct w x.1 y.2 x.2 y.1

def plus (w : ℕ) (x y : Fraction) : Output :=
  let a := product w x.1 y.2
  let b := product w y.1 x.2
  let d := product w x.2 y.2
  let u := combine (w+w) a.1 b.1
  let z := canonical (w+w+1) u.1 d.1
  (z.1,a.2+b.2+d.2+u.2+z.2)

def plusFee (w : ℕ) := mulFee w + mulFee w + mulFee w + ((w+w)+(w+w)+1)
    + (w+w+1+1+reduceFee (w+w+1))

variable {b : ℕ} {x y : ℚ}

theorem fit_word (h : Width b x) : x.num.natAbs < 2^(b+1) ∧ (x.den : ℤ).natAbs < 2^(b+1) := by
  have le : (2:ℕ)^b < 2^(b+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [Int.natAbs_natCast]
  exact ⟨h.1.trans_lt le,h.2.trans_lt le⟩

theorem times_spec (hx : Width b x) (hy : Width b y) :
    (times (b+1) (word x) (word y)).1 = word (x*y) ∧
    (times (b+1) (word x) (word y)).2 ≤ productFee (b+1) := by
  have h := scaledProduct_spec _ _ _ _ _ (fit_word hx).1 (fit_word hy).1
    (fit_word hx).2 (fit_word hy).2
  rw [← Rat.divInt_mul_divInt',Rat.num_divInt_den,Rat.num_divInt_den] at h
  exact h

theorem ratio_spec (hx : Width b x) (hy : Width b y) :
    (ratio (b+1) (word x) (word y)).1 = word (x/y) ∧
    (ratio (b+1) (word x) (word y)).2 ≤ productFee (b+1) := by
  rw [Rat.div_def']
  exact scaledProduct_spec _ _ _ _ _ (fit_word hx).1 (fit_word hy).2
    (fit_word hx).2 (fit_word hy).1

theorem plus_spec (hx : Width b x) (hy : Width b y) :
    (plus (b+1) (word x) (word y)).1 = word (x+y) ∧
    (plus (b+1) (word x) (word y)).2 ≤ plusFee (b+1) := by
  obtain ⟨u,d⟩ := fit_word hx
  obtain ⟨v,e⟩ := fit_word hy
  obtain ⟨a,ca⟩ := product_spec _ _ _ u e
  obtain ⟨c,cc⟩ := product_spec _ _ _ v d
  obtain ⟨f,cf⟩ := product_spec _ _ _ d e
  obtain ⟨g,cg⟩ := combine_spec _ _ _ (fits u e) (fits v d)
  let w := b+1
  have size : (x.num*y.den+y.num*x.den).natAbs < 2^(w+w+1) := by
    rw [pow_succ,mul_two]
    exact (Int.natAbs_add_le _ _).trans_lt (Nat.add_lt_add (fits u e) (fits v d))
  have den := (fits d e).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (w+w)))
  obtain ⟨ans,cost⟩ := canonical_spec _ _ _ size den
  rw [← Int.natCast_mul,← Rat.mkRat_eq_divInt,← Rat.add_def'] at ans
  simp only [plus,word,a,c,f,g]
  exact ⟨ans,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca cc) cf) cg) cost⟩

#print axioms times_spec
#print axioms ratio_spec
#print axioms plus_spec
#guard (plus 5 (-2,3) (5,6)).1 == (1,6)
#guard (plus 5 (-2,3) (2,3)).1 == (0,1)
#guard (times 5 (-2,3) (-9,8)).1 == (3,4)
#guard (ratio 5 (2,3) (-4,5)).1 == (-5,6)
#guard (ratio 5 (-1,3) (0,1)).1 == (0,1)
end CorrelationClustering.Astra.Exec.Bits
