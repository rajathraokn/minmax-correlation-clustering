import CorrelationClustering.AstraPivotBasis
import CorrelationClustering.AstraCutGrowth
import CorrelationClustering.AstraWidths

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- A common denominator and a bound on the scaled integer numerator. -/
def Cell (D b : ℕ) (x : ℚ) := ∃ z : ℤ, z.natAbs ≤ 2^b ∧ x * D = z

def detBits (p b : ℕ) := p*p + b*p

theorem det_cell {D b : ℕ} (A : Mat κ) (small : ∀ j k, Cell D b (A j k)) :
    Cell (D ^ Fintype.card κ) (detBits (Fintype.card κ) b) A.det := by
  choose z hz e using small
  let Z : Matrix κ κ ℤ := of z
  have cap (j k) : |Z j k| ≤ ((2^b : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz j k
  refine ⟨Z.det,?_,?_⟩
  · have le := det_le Z (2^b) cap
    rw [← Int.natCast_natAbs] at le
    let p := Fintype.card κ
    have d : Z.det.natAbs ≤ p.factorial * (2^b)^p := by exact_mod_cast le
    unfold detBits
    rw [pow_add,pow_mul,pow_mul]
    exact d.trans (Nat.mul_le_mul_right _ ((Nat.factorial_le_pow p).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le p)))
  · have eq : Z.map (Int.castRingHom ℚ) = (D : ℚ) • A := by
      ext j k
      exact (e j k).symm.trans (mul_comm _ _)
    have h : (Z.map (Int.castRingHom ℚ)).det = (Z.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det Z).symm
    rw [eq,det_smul] at h
    rw [Nat.cast_pow,mul_comm]
    exact h

theorem quotient_width {D b : ℕ} {u v x : ℚ} (hd : 0 < D)
    (hu : Cell D b u) (hv : Cell D b v) (nz : v ≠ 0) (e : x*v = u) : Width b x := by
  obtain ⟨z,hz,eq⟩ := hu
  obtain ⟨d,hD,ed⟩ := hv
  have n : (d : ℚ) ≠ 0 := ed ▸ mul_ne_zero nz (by positivity : (D : ℚ) ≠ 0)
  have dn : d ≠ 0 := by exact_mod_cast n
  have frac : x = Rat.divInt z d := by
    rw [Rat.divInt_eq_div,eq_div_iff n,← ed,← mul_assoc,e,eq]
  obtain ⟨k,a,c⟩ := Rat.num_den_mk dn frac
  have den : d.natAbs = k.natAbs * x.den := by simpa [Int.natAbs_mul] using congrArg Int.natAbs c
  have num : z.natAbs = k.natAbs * x.num.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs a
  have pos : 0 < k.natAbs := Nat.pos_of_mul_pos_right (den ▸ Int.natAbs_pos.mpr dn)
  exact ⟨(Nat.le_mul_of_pos_left _ pos).trans (num.symm.le.trans hz),
    (Nat.le_mul_of_pos_left _ pos).trans (den.symm.le.trans hD)⟩

theorem BasisInv.width {D b : ℕ} {A R L T : Mat κ} (h : BasisInv (Cell D b) A R L T)
    (hd : 0 < D) (small : ∀ j k, Cell D b (A j k)) :
    let w := detBits (Fintype.card κ) b
    Width w R.det ∧ ∀ j k, Width w (R j k) := by
  have base := det_cell L h.bound
  have pos : 0 < D ^ Fintype.card κ := by positivity
  refine ⟨quotient_width pos (det_cell A small) base h.nz ((mul_comm _ _).trans h.volume),?_⟩
  intro j k
  rcases h.rows j with fixed|same
  · rw [fixed.1,Matrix.one_apply]
    have one : 1 ≤ 2 ^ detBits (Fintype.card κ) b := Nat.one_le_pow _ _ (by decide)
    split <;> simp [Width,one]
  · have cap (u v) : Cell D b (L.updateCol j (fun l => (L*T) l k) u v) := by
      by_cases a : v = j
      · subst v; rw [updateCol_self,h.repr]; exact small _ _
      · rw [updateCol_ne a]; exact h.bound _ _
    rw [← same]
    exact quotient_width pos (det_cell _ cap) base h.nz (replace_det L T j k).symm

#print axioms det_cell
#print axioms BasisInv.width

/-- The selected pivot and every recursive input and return value of run.
The failing search is terminal, even when columns remain. -/
def During (xs : List κ) (w : ℕ) : List κ → Mat κ → Prop
  | [], R => Width w (run xs [] R) ∧ ∀ j k, Width w (R j k)
  | i::is, R =>
    (Width w (run xs (i::is) R) ∧ ∀ j k, Width w (R j k)) ∧
    ∀ j, xs.find? (fun l => decide (R l i ≠ 0)) = some j →
      During xs w is (table xs (sweep (exchange R i j) i)).1

theorem during_aux {D b : ℕ} {xs : List κ} (all : ∀ i, i ∈ xs)
    (hd : 0 < D) (A : Mat κ) (small : ∀ j k, Cell D b (A j k))
    (is : List κ) (R L T : Mat κ) (h : BasisInv (Cell D b) A R L T)
    (done : ∀ k, k ∉ is → Fixed R k) : During xs (detBits (Fintype.card κ) b) is R := by
  induction is generalizing R L T with
  | nil => rw [During,run_spec all _ _ done]; exact h.width hd small
  | cons i is ih =>
    rw [During,run_spec all _ _ done]
    refine ⟨h.width hd small,?_⟩
    intro j chosen
    have nz : R j i ≠ 0 := by simpa using List.find?_some chosen
    have pivot : exchange R i j i i ≠ 0 := by simpa [exchange] using nz
    obtain ⟨U,V,inv⟩ := (h.swap _ _ nz).step small _ pivot
    rw [table_eq all]
    apply ih _ U V inv
    intro k hk
    by_cases e : k = i
    · subst k; exact fixed_sweep _ _ pivot
    exact keep_sweep _ _ _ pivot e (keep_exchange _ _ _ _ nz e
      (done k (by simp [e,hk])))

theorem during {D b : ℕ} {xs : List κ} (all : ∀ i, i ∈ xs)
    (hd : 0 < D) (le : D ≤ 2^b) (A : Mat κ) (small : ∀ j k, Cell D b (A j k)) :
    During xs (detBits (Fintype.card κ) b) xs (table xs A).1 := by
  rw [table_eq all]
  exact during_aux all hd A small xs A 1 A
    (init_inv A ⟨0,by simp,by simp⟩ ⟨D,by simpa using le,by simp⟩)
    (fun k hk => (hk (all k)).elim)

#print axioms during
end CorrelationClustering.Astra.LP.Elim
