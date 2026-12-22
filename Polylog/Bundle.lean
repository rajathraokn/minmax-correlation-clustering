import Polylog.Invoice

/-! All metrics in the bundle are charged once at the beginning
of the call, independently of the number of peeled parts. -/
namespace Polylog.Fund
open Finset Shared
variable {V I : Type} [DecidableEq V]

structure Bundle (P : Plan V) (U : Finset V) (d : Matrix V) (S : Finset I)
    (t : I → Matrix V) : Prop where
  verts : U ⊆ P.G.verts
  root : Basic P.G P.B U 1 d
  joint : ∀ i ∈ S, Basic P.G P.B U 1 (t i)
  count : S.card ≤ (P.J+1)

variable {P : Plan V} {U Y : Finset V} {d : Matrix V} {S : Finset I} {t : I → Matrix V}

omit [DecidableEq V] in
theorem smaller {x : Matrix V} (h : Basic P.G P.B Y 1 x) (sub : U ⊆ Y) :
    Basic P.G P.B U 1 x := by
  refine ⟨h.1,h.2.1,fun u hu => h.2.2.1 u (sub hu),
    fun _ hu _ hv => h.sym (sub hu) (sub hv),
    fun _ hu _ hv _ hw => h.tri (sub hu) (sub hv) (sub hw),fun u hu => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
    mul_nonneg (P.G.pos_nn u v) (h.2.1 u v).1).trans (h.2.2.2.2.2 u (sub hu))

namespace Bundle
variable (h : Bundle P U d S t)
include h

theorem charges (u v : V) :
    0 ≤ restrict U d u v ∧ ∀ i ∈ S, 0 ≤ restrict U (t i) u v := by
  unfold restrict
  split
  · exact ⟨(h.root.2.1 u v).1,fun i hi => ((h.joint i hi).2.1 u v).1⟩
  · exact ⟨le_rfl,fun _ _ => le_rfl⟩

theorem valid : Bill P U (invoice U d S t) := by
  refine ⟨fun u v => add_nonneg (h.charges u v).1 (sum_nonneg (h.charges u v).2),?_⟩
  intro u _
  by_cases hu : u ∈ U
  · have c : P.weight (fun x y => ∑ i ∈ S, restrict U (t i) x y) u ≤ (S.card:ℚ)*P.B := by
      unfold Plan.weight
      simp only [mul_sum]
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => row (P := P) (h.joint i hi) Subset.rfl h.verts hu
    have r := row (P := P) h.root Subset.rfl h.verts hu
    unfold invoice
    rw [Plan.plus]
    simp only [reserve,hu,ite_true,Nat.cast_one,one_mul,Plan.unitCost,Nat.cast_add]
    linarith only [c,r,mul_le_mul_of_nonneg_right
      (show (S.card:ℚ) ≤ (P.J:ℚ)+1 by exact_mod_cast h.count) P.bn]
  · simp [Plan.weight,invoice,restrict,reserve,hu]

theorem dominates {u v} (hu : u ∈ U) (hv : v ∈ U) :
    d u v ≤ invoice U d S t u v ∧ ∀ i ∈ S, t i u v ≤ invoice U d S t u v := by
  have p := h.charges u v
  unfold invoice
  constructor
  · exact le_trans (by simp [restrict,hu,hv] : d u v ≤ restrict U d u v)
      (le_add_of_nonneg_right (sum_nonneg p.2))
  · intro i hi
    exact le_trans (by simp [restrict,hu,hv] : t i u v ≤ restrict U (t i) u v)
      ((single_le_sum p.2 hi).trans (le_add_of_nonneg_left p.1))

end Bundle
end Polylog.Fund



