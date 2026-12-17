import CorrelationClustering.AstraPartial
import Mathlib.Data.Rat.Lemmas

namespace CorrelationClustering.Astra
open LP
variable {V : Type*}

/-- Magnitudes of the reduced numerator and denominator. Allow one
additional bit at the endpoint 2^b and a sign bit for the numerator. -/
def Width (b : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

theorem Width.mono {a b : ℕ} {x : ℚ} (h : Width a x) (le : a ≤ b) : Width b x :=
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) le
  ⟨h.1.trans bound,h.2.trans bound⟩

theorem Scaled.reduced {D M : ℕ} {x : ℚ} (h : Scaled D M x) (hd : 0 < D) :
    x.num.natAbs ≤ M*D ∧ x.den ≤ D := by
  obtain ⟨z,le,e⟩ := h
  have frac : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff (by positivity : (D : ℚ) ≠ 0)).mpr e
  obtain ⟨k,hz,hD⟩ := Rat.num_den_mk (by positivity : (D : ℤ) ≠ 0) frac
  have den : D = k.natAbs * x.den := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hD
  have num : z.natAbs = k.natAbs * x.num.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hz
  have pos : 0 < k.natAbs := Nat.pos_of_mul_pos_right (den ▸ hd)
  have size : z.natAbs ≤ M*D := by
    rw [← Int.natCast_natAbs] at le
    exact_mod_cast le
  exact ⟨(Nat.le_mul_of_pos_left _ pos).trans (num.symm.le.trans size),
    (Nat.le_mul_of_pos_left _ pos).trans_eq den.symm⟩

theorem Scaled.width {D M b : ℕ} {x : ℚ} (h : Scaled D M x) (hd : 0 < D)
    (bound : D ≤ 2^b) : Width (M+b) x := by
  obtain ⟨a,c⟩ := h.reduced hd
  refine ⟨a.trans ?_,(c.trans bound).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le bound

theorem LP.OnGrid.width {D b : ℕ} {x : ℚ} (h : OnGrid D x) (hd : 0 < D)
    (bound : D ≤ 2^b) : Width b x := by
  obtain ⟨a,le,e⟩ := h
  have sc : Scaled D 1 x :=
    ⟨a,by simpa using le,by rw [e,div_mul_cancel₀ _ (by positivity)]; simp⟩
  obtain ⟨num,den⟩ := sc.reduced hd
  exact ⟨(by simpa using num : x.num.natAbs ≤ D).trans bound,den.trans bound⟩

theorem ring_width {n : ℕ} {x : ℚ} (h : Scaled n.factorial n x) :
    Width (n+n*n) x := by
  apply h.width (Nat.factorial_pos n)
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)

theorem row_width {r D b n : ℕ} {w : Col V → ℚ} (hd : 0 < D) (bits : D ≤ 2^b)
    (enc : Encoded w r D) (ts : List (ℤ × Col V)) (len : ts.length ≤ n+3)
    (small : ∀ t ∈ ts, t.1.natAbs ≤ n+1 ∧ t.2.1.length ≤ r) :
    Width ((n+3)*(n+1)+b) (ts.map (fun t => (t.1 : ℚ)*w t.2)).sum :=
  ((check_partial hd enc ts small).width hd bits).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)

/-- Both possible sums when the parent entry is added before or after
the tree terms, for every subset of an actual Kruskal tree. -/
theorem mixture_width [DecidableEq V] {J : Moments V} {pos : V → Finset V}
    {B : ℝ} {w : Col V → ℚ} {D b n r : ℕ} (ok : Valid J pos B (r+1))
    (eq : Realizes J (fun c => w c) (r+1)) (hd : 0 < D) (bits : D ≤ 2^b)
    (enc : Encoded w (r+1) D) (qs : List V) (ne : qs.toFinset.Nonempty)
    (size : qs.toFinset.card ≤ n) (P : Finset (Sym2 V)) (sub : P ⊆ tree w qs)
    (h : History V) (len : h.length ≤ r) (a c x y : V) :
    let m := ∑ e ∈ P, w (h ++ [e],a,c,x,y) / probability w e
    let L := n+1 + (b + n*(b+1))
    Width L m ∧ Width L (w (h,a,c,x,y) + m) := by
  obtain ⟨T,edges⟩ := tree_spec eq qs ne
  have card : (tree w qs).card + 1 ≤ qs.toFinset.card := by rw [← edges]; exact T.card_le
  obtain ⟨E,he,le,sum⟩ := update_partial ok eq hd enc _ card P sub
  have bound : E ≤ 2^(n*(b+1)) := by
    apply le.trans
    have cap := Nat.mul_le_mul (Nat.pow_le_pow_left bits qs.toFinset.card)
      (Nat.lt_two_pow_self (n := qs.toFinset.card)).le
    rw [← pow_mul,← pow_add] at cap
    exact cap.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have total := sum h len a c x y
  have parent := enc (h,a,c,x,y) (Nat.le_succ_of_le len)
  have prod : D*E ≤ 2^(b+n*(b+1)) := by rw [pow_add]; exact Nat.mul_le_mul bits bound
  exact ⟨((sum_partial hd parent total).width (by positivity) prod).mono (by omega),
    (total.width he bound).mono (by omega)⟩

#print axioms Scaled.reduced
#print axioms ring_width
#print axioms row_width
#print axioms mixture_width
end CorrelationClustering.Astra
