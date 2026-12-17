import CorrelationClustering.AstraSigned
import CorrelationClustering.AstraExponent

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- At zero budget, every positive neighbor belongs to the same zero class. -/
theorem round_zero {G : SignedGraph V} {J : Moments V} {r : ℕ} (ok : Relaxation G J 0 r) :
    ∃ g : V → V, G.maxCost g = 0 := by
  let d := (J []).sep
  obtain ⟨g,eq⟩ := relabel (fun x => d x)
  refine ⟨g,Nat.eq_zero_of_le_zero (signed_loss ok g 0 ?_ ?_)⟩
  · intro x y e
    have same := congrFun ((eq x y).mp e) y
    change (J []).sep x y = (J []).sep y y at same
    rw [same,JointSep.sep_self]; norm_num
  intro x
  apply Nat.le_zero.mpr
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hp,ne⟩ := Finset.mem_filter.mp hy
  have z : (J []).sep x y ≤ 0 := by
    simpa using (Finset.single_le_sum (f := (J []).sep x)
      (fun w _ => (J []).sep_nonneg x w) hp).trans (ok.valid.base x)
  apply ne
  apply (eq y x).mpr
  funext w
  change (J []).sep y w = (J []).sep x w
  linarith [(J []).sep_triangle y x w,(J []).sep_triangle x y w,(J []).sep_comm x y]

noncomputable def factor (ε : ℝ) : ℝ :=
  let r := ⌈4/ε⌉₊
  (2097152 * (2 / (ε / (4*r)) + 1)^2)^r + 2

/-- Rounding guarantee on arbitrary signed simple graphs, including missing
edges, empty instances and zero budget. The input is a feasible relaxation.
This is a mathematical existence proof. It does not assert a runtime bound. -/
theorem round_relaxation (G : SignedGraph V) (ε : ℝ) (he : 0 < ε)
    (J : Moments V) (B : ℕ) (ok : Relaxation G J B ⌈4/ε⌉₊) :
    ∃ g : V → V, (G.maxCost g : ℝ) ≤ factor ε * (Fintype.card V : ℝ)^ε * B := by
  by_cases zero : B = 0
  · subst B
    obtain ⟨g,hg⟩ := round_zero ok
    exact ⟨g,by simp [hg]⟩
  by_cases empty : Fintype.card V = 0
  · have cost : G.maxCost id = 0 := Nat.eq_zero_of_le_zero (by
      simpa [empty] using G.maxCost_le_card_sub_one id)
    exact ⟨id,by simp [empty,cost,Real.zero_rpow he.ne']⟩
  let n : ℝ := Fintype.card V
  let r := ⌈4/ε⌉₊
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hn' : 0 < n := by linarith
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k,hk,size,enough,count⟩ := round_count (Fintype.card V) (by omega)
  have fits := epsilon_scale n B ε hn hb he
  let A := n^(ε/4)
  let F := (2097152 * (k : ℝ)^2)^r
  let C := (2097152 * (2 / (ε / (4*r)) + 1)^2)^r
  obtain ⟨g,diam,pos⟩ := depth_rounding G.pos B (by linarith) k hk r Finset.univ 1 A
    (by simpa using size) (by simpa using enough) (by simpa [n,A,r] using fits) J ok.valid
  have cost := signed_loss ok g ⌊F * B * A^2⌋₊
    (fun x y e => diam x (Finset.mem_univ _) y (Finset.mem_univ _) e)
    (fun x => by simpa [SignedGraph.posErr,F,A,r] using pos x (Finset.mem_univ _))
  have absorbed : F ≤ C * n^(ε/2) := absorb_rounds n ε hn he k r hr count
  have square : A^2 = n^(ε/2) := by
    unfold A
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1; push_cast; ring
  have product : n^(ε/2) * n^(ε/2) = n^ε := by
    rw [← Real.rpow_add hn']; congr 1; ring
  refine ⟨g,?_⟩
  calc
    _ ≤ (⌊F * B * A^2⌋₊ : ℝ) + 2 * B := by exact_mod_cast cost
    _ ≤ F * B * A^2 + 2 * B := by
      have hf : 0 ≤ F := by unfold F; positivity
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    _ ≤ C * n^(ε/2) * B * n^(ε/2) + 2 * n^ε * B := by
      rw [square]
      exact add_le_add (by gcongr)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
          (Real.one_le_rpow hn he.le)) (by positivity))
    _ = (C + 2) * n^ε * B := by linear_combination C * B * product

#print axioms round_zero
#print axioms round_relaxation
end CorrelationClustering.Astra
