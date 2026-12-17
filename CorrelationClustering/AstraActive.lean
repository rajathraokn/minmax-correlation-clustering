import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

namespace CorrelationClustering.Astra.LP
open Filter Set
open scoped Topology
variable {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]

/-- At an extreme point of finitely many closed halfspaces, the active
rows have trivial common kernel. No full-dimensionality is required. -/
theorem active_kernel (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) {x : E}
    (vertex : x ∈ {y | ∀ i, A i y ≤ b i}.extremePoints ℝ)
    (v : E) (ann : ∀ i, A i x = b i → A i v = 0) : v = 0 := by
  have feasible (d : E) (zero : ∀ i, A i x = b i → A i d = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i, A i (x + t • d) ≤ b i := by
    apply eventually_all.mpr
    intro i
    by_cases tight : A i x = b i
    · exact Eventually.of_forall fun t => by simp [map_add,map_smul,zero i tight,tight]
    have slack := lt_of_le_of_ne (vertex.1 i) tight
    have cont : ContinuousAt (fun t : ℝ => A i x + t * A i d) 0 := by fun_prop
    have lt : A i x + (0 : ℝ) * A i d < b i := by simpa using slack
    filter_upwards [cont.eventually (gt_mem_nhds lt)] with t ht
    simpa [map_add,map_smul] using (show A i x + t * A i d ≤ b i from le_of_lt ht)
  have both := (feasible v ann).and (feasible (-v) (by intro i h; simp [ann i h]))
  obtain ⟨t,⟨plus,minus⟩,hne⟩ :=
    ((both.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).and
      self_mem_nhdsWithin).exists
  have eq : x + t • v = x := by
    apply (mem_extremePoints_iff_left.mp vertex).2 _ plus _ minus
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have z : t • v = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  exact (smul_eq_zero.mp z).resolve_left hne

#print axioms active_kernel
end CorrelationClustering.Astra.LP
