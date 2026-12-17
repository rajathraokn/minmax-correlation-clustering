import CorrelationClustering.AstraAssemble
import CorrelationClustering.AstraRatTree
import CorrelationClustering.AstraDyadic

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Depth recursion uses rational distances and squared integer scales.
A light call reuses the moment table. A heavy call conditions on the tree. -/
def program (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℚ → ℕ → (Col V → ℚ) → V → V
  | 0, _, _, _, _ => id
  | r+1, S, D, Z, w =>
    let μ : ℚ := 1 / (128 * Z)
    let t : ℚ := 1 / (524288 * k * Z)
    assemble xs (distance w) S D μ (μ/256) t k (threshold B Z r)
      (fun P => program xs B k r P t (lightZ k Z) w)
      (fun H qs =>
        let K := qs.toFinset.card
        program xs B k r H (1/K) (heavyZ k Z) (update w (tree w qs) K))

theorem weaken [PseudoMetricSpace V] {pos : V → Finset V} {D : ℝ} {a b : ℕ}
    {S : Finset V} {f : V → V} (le : a ≤ b) (h : Solves pos D a S f) :
    Solves pos D b S f := ⟨h.1,fun v hv => (h.2 v hv).trans le⟩

theorem program_spec (all : ∀ x, x ∈ vs) (pos : V → Finset V) (B k : ℕ)
    (hb : 0 < B) (hk : 0 < k) (r : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (A : ℝ)
    (root : Real.sqrt Z = A) (size : Real.log S.card ≤ k) (enough : S.card < 2 ^ k)
    (fits : Fits S.card B D A r) (J : Moments V) (w : Col V → ℚ)
    (ok : Valid J pos B r) (eq : Realizes J (fun c => w c) r) :
    @Solves V _ (J []).metric pos D ⌊(2097152 * (k : ℝ)^2)^r * B * A^2⌋₊ S
      (program vs B k r S D Z w) := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hb' : (0 : ℝ) < B := by positivity
  induction r generalizing S D Z A J w with
  | zero =>
    rw [program]
    refine ⟨?_,?_⟩
    · intro x _ y _ e
      change x = y at e
      change (J []).sep x y < _
      rw [e,JointSep.sep_self]; linarith [fits.2.1]
    intro x _
    apply le_trans (show _ ≤ S.card from
      Finset.card_le_card fun _ hw => (Finset.mem_filter.mp hw).2.1)
    apply Nat.le_floor
    rw [pow_zero,one_mul]
    exact fits.2.2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hb'.le fits.2.2.1) (sq_nonneg _))
  | succ r ih =>
    letI : PseudoMetricSpace V := (J []).metric
    let F := (2097152 * (k : ℝ)^2)^r
    let μ : ℚ := 1/(128*Z)
    let R : ℚ := μ/256
    let t : ℚ := 1/(524288*k*Z)
    let M := threshold B Z r
    let X := Real.sqrt (524288*k*A^2)
    let L := ⌊F * B * X^2⌋₊
    let C := ⌊F * B * (k*A)^2⌋₊
    have ha := fits.1
    have ha' : 0 < A := by linarith
    have square : (Z : ℝ) = A^2 := by rw [← root,Real.sq_sqrt (by positivity)]
    have hz : 0 < Z := by exact_mod_cast (show (0 : ℝ) < Z by rw [square]; positivity)
    have em : (μ : ℝ) = 1/(128*A^2) := by unfold μ; push_cast; rw [square]
    have et : (t : ℝ) = 1/(524288*k*A^2) := by unfold t; push_cast; rw [square]
    have hm : M = ⌊(B : ℝ) * A^r⌋₊ := by rw [← root]; exact threshold_eq B Z r
    have ht : 0 < t := by unfold t; positivity
    have room : 128 * μ ≤ D := by
      suffices 128 * (μ : ℝ) ≤ D by exact_mod_cast this
      rw [em,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [fits.2.2.2.1]
    have scale : R = 8 * (↑(2*k : ℕ) : ℚ) * t := by
      unfold R μ t
      push_cast
      field_simp
      ring
    have radius : μ = 256 * R := by unfold R; ring
    rw [program]
    suffices bound : k * (L + ⌊2 * (B : ℝ) / t⌋₊) + C + ⌊4 * (B : ℝ) / μ⌋₊ ≤
        ⌊(2097152 * (k : ℝ)^2)^(r+1) * B * A^2⌋₊ by
      apply weaken bound
      apply assemble_spec all (d := distance w) (distance_eq eq) S pos D μ R t B k M L C hk ht
        scale radius room size enough ok.base
      · intro P sub small
        have n : (P.card : ℝ) ≤ B*A^r := by
          rw [hm] at small
          exact le_trans (by exact_mod_cast small) (Nat.floor_le (by positivity))
        have weak : Valid J pos B r := ⟨ok.base,fun h len => ok.next h (by omega),
          fun h len => ok.joint h (by omega)⟩
        exact ih P t (lightZ k Z) X (by rw [(child_scales k Z).1,root])
          (log_subset sub size) (lt_of_le_of_lt (Finset.card_le_card sub) enough)
          (by rw [et]; exact light_scale ha hk1 hb' n) J w weak (fun h le => eq h (by omega))
      · intro H sub qs _ many n pack cover
        have upper := residual_size fits hk1 hb'
        have m : (B : ℝ)*A^r ≤ (M : ℝ) + 1 := by rw [hm]; exact (Nat.lt_floor_add_one _).le
        rw [em] at n pack
        let K := qs.toFinset.card
        obtain ⟨W,valid,realized,transfer⟩ := child_spec hb'.le ok (w := w) eq qs
          (Finset.card_pos.mp (by omega))
        have child := ih H (1/K) (heavyZ k Z) (k*A) (by rw [(child_scales k Z).2,root])
          (log_subset sub size) (lt_of_le_of_lt (Finset.card_le_card sub) enough)
          (by
            push_cast
            exact heavy_scale ha hk1 hb' (K := K) (by exact_mod_cast many) m
              (n.trans upper) (pack.trans upper)) W _ valid realized
        refine ⟨?_,child.2⟩
        intro x hx y hy e
        obtain ⟨a,ha,da⟩ := cover x hx
        obtain ⟨b,hb,db⟩ := cover y hy
        have small := child.1 x hx y hy e
        have hR : 0 < R := by rw [scale]; positivity
        have xy := transfer a ha b hb x y R (by positivity) da db
          (small.trans_eq (by push_cast; unfold K; ring))
        change (J []).sep x y < _
        linarith [show (μ : ℝ) = 256 * R by exact_mod_cast radius]
    have hf : 1 ≤ F := one_le_pow₀ (by nlinarith [show 1 ≤ (k : ℝ)^2 by nlinarith])
    have hf' : 0 < F := by linarith
    apply Nat.le_floor
    rw [pow_succ',em,et]
    push_cast
    apply le_trans _ (step_cost hf hk1 ha hb')
    have l : (L : ℝ) ≤ F * B * X^2 := Nat.floor_le (by positivity)
    have c : (C : ℝ) ≤ F * B * (k*A)^2 := Nat.floor_le (by positivity)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add l (Nat.floor_le (by positivity))) (by positivity)) c) (Nat.floor_le (by positivity))

#print axioms program_spec
end CorrelationClustering.Astra.Exec
