import Polylog.Stamp
import Polylog.History

/-! Separate the metric coordinates that are charged by the LP from
the coordinates watched by a particular record. An old child can watch
a growing subdomain and a window child can watch a single matrix. -/
namespace Polylog.Motion
open Finset Grid
variable {A : Type}

/-- An optimizer history restricted to a finite prefix. No assumptions
are made on values outside the prefix, including feasibility. -/
structure Stream (A : Type) where
  N : ℕ
  m : ℕ
  d : ℕ
  S : ℕ → Finset A
  K : ℕ → Set (A → ℚ)
  f : ℕ → A → ℚ
  q : ℕ → A → ℚ

namespace Stream
variable (U : Stream A)
def clock (i : ℕ) := value (U.S i) (U.q i)
def error := 4*((U.d:ℚ)*mesh U.m)

structure Valid : Prop where
  pos : 0 < U.m
  size : ∀ i ≤ U.N, (U.S i).card ≤ U.d
  inc : ∀ i j, i ≤ j → j ≤ U.N → U.S i ⊆ U.S j
  opt : ∀ i ≤ U.N, Opt (U.S i) U.m (U.K i) (fun _ => 0) (U.f i) (U.q i)
  nested : ∀ i j, i ≤ j → j ≤ U.N → U.K j ⊆ U.K i
  mid : ∀ i ≤ U.N, ∀ x ∈ U.K i, ∀ y ∈ U.K i,
    (fun a => (x a+y a)/2) ∈ U.K i

end Stream

structure Trace (S : ℕ → Finset A) (f : ℕ → A → ℚ) (N : ℕ)
    (c : ℕ → ℚ) (η : ℚ) : Prop where
  en : 0 ≤ η
  nonneg : ∀ i ≤ N, 0 ≤ c i
  mono : ∀ i j, i ≤ j → j ≤ N → c i ≤ c j
  step : ∀ i j, i ≤ j → j ≤ N → energy (S i) f i (fun _ => j) ≤ c j-c i+η

namespace Stream
variable {U : Stream A} (p : U.Valid)
include p

theorem Valid.trace : Trace U.S U.f U.N U.clock U.error := by
  have move (i j) (ij : i ≤ j) (jN : j ≤ U.N) := by
    have old := p.opt i (ij.trans jN)
    have new := p.opt j jN
    have mem := p.nested i j ij jN new.mem
    exact old.forward new (p.inc i j ij jN) mem
      (p.mid i (ij.trans jN) _ old.mem _ mem) p.pos
  refine ⟨by unfold error mesh; positivity,fun i hi => (p.opt i hi).range.1,
    fun i j ij jN => (move i j ij jN).1,?_⟩
  intro i j ij jN
  refine (move i j ij jN).2.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast p.size _ jN) (sq_nonneg _)) (by norm_num : (0:ℚ) ≤ 4)

theorem Valid.upper {i : ℕ} (hi : i ≤ U.N) :
    U.clock i ≤ 2*U.d := by
  apply (p.opt i hi).range.2.trans
  have := p.size _ hi
  gcongr

end Stream

namespace Trace
variable {S : ℕ → Finset A} {f : ℕ → A → ℚ} {N : ℕ}
    {c : ℕ → ℚ} {η : ℚ} (p : Trace S f N c η)
include p

/-- A child can start late and can skip parent observations. -/
theorem watch {B : Type} (e : B ↪ A) (T : ℕ → Finset B)
    (t : ℕ → ℕ) (n : ℕ) (mono : Monotone t) (endTime : t n ≤ N)
    (sub : ∀ i ≤ n, ∀ a ∈ T i, e a ∈ S (t i)) :
    Trace T (fun i a => f (t i) (e a)) n (fun i => c (t i)) η := by
  refine ⟨p.en,fun i hi => p.nonneg _ ((mono hi).trans endTime),
    fun i j ij hi => p.mono _ _ (mono ij) ((mono hi).trans endTime),?_⟩
  intro i j ij hi
  have h : (T i).map e ⊆ S (t i) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact sub _ (ij.trans hi) a ha
  have m := p.step _ _ (mono ij) ((mono hi).trans endTime)
  refine le_trans ?_ m
  unfold energy
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)
  rw [sum_map]

end Trace
end Polylog.Motion
