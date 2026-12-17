import CorrelationClustering.AstraTreeRun

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits Bits.Radial
variable {V : Type*} {n r s : ℕ} {w : Col V → ℚ}

def unitCost (b : ℕ) := scalarFee (b+1)

/-- The symmetric charge depends only on the two word widths. -/
def cell (x y : ℚ) := (minCell x y,cmpFee (max (digits x) (digits y))+2)

theorem cell_comm (x y : ℚ) : cell x y = cell y x := by
  simp only [cell,minCell_eq,min_comm x y,max_comm (digits x) (digits y)]

def prob (d : V → V → ℚ) : Sym2 V → ℚ × ℕ :=
  Sym2.lift ⟨fun a b => cell (d a b) (d b a),fun _ _ => cell_comm _ _⟩

theorem cell_paid (x y : ℚ) : (leRat x y).2 + 2 ≤ (cell x y).2 :=
  Nat.add_le_add_right (cross_spec x y.num y.den y.den_pos).2 _

theorem prob_eq (w : Col V → ℚ) (e : Sym2 V) :
    (prob (distance w) e).1 = probability w e := by
  exact Sym2.inductionOn e (fun _ _ => minCell_eq _ _)

theorem widen [DecidableEq V] (h : SafeState n r s w) (c : Col V) (len : c.1.length ≤ s) :
    Width (mixBits n r) (w c) :=
  (h.1 c len).mono (by unfold mixBits; omega)

theorem prob_spec [DecidableEq V] (h : SafeState n r s w) (e : Sym2 V) :
    Width (mixBits n r) (probability w e) ∧
    (prob (distance w) e).2 ≤ unitCost (mixBits n r) := by
  induction e using Sym2.ind with
  | h a b =>
    have u : Width (mixBits n r) (distance w a b) := widen h ([],a,b,a,b) (Nat.zero_le _)
    have v : Width (mixBits n r) (distance w b a) := widen h ([],b,a,b,a) (Nat.zero_le _)
    simp only [probability,prob,Sym2.lift_mk,cell]
    constructor
    · rw [min_def]; split <;> assumption
    · have le := max_le (digits_le u) (digits_le v)
      apply le_trans (b := cmpFee (mixBits n r+1)+2)
      · unfold cmpFee mulFee
        gcongr
      unfold unitCost scalarFee cmpFee mulFee
      nlinarith [Nat.zero_le ((mixBits n r)^3)]

theorem width_nat {k : ℕ} (hk : k ≤ n) : Width (mixBits n r) k := by
  have t : k ≤ 2^mixBits n r := (show k ≤ mixBits n r by unfold mixBits; omega).trans
    Nat.lt_two_pow_self.le
  simpa [Width] using And.intro t (Nat.one_le_pow (mixBits n r) 2 (by decide))

#print axioms cell_paid
#print axioms prob_spec
end CorrelationClustering.Astra.Exec.Mix
