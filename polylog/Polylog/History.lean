import Polylog.Quota
import Polylog.Register

namespace Polylog.Motion
open Finset
variable {V A : Type}

/-- Hypotheses on a prefix of one epoch. The column type can include
an arbitrary index of the joint query family. -/
structure Segment (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ)
    (N b : ℕ) (z : ℚ) (L : ℕ) (η : ℚ) (c : ℕ → ℚ) : Prop where
  hl : 0 < L
  hb : 0 < b
  hz : 0 < z
  en : 0 ≤ η
  size : T.card ≤ 2^L
  small : 2^L*η ≤ allowance b z L
  clock : ∀ i j, i ≤ j → j ≤ N →
       energy (T ×ˢ B) f i (fun _ => j) ≤ c j-c i + η
  span : ∀ i ≤ N, c i - c 0 ≤ allowance b z L

variable {T : Finset V} {B : Finset A} {f : ℕ → V × A → ℚ}
    {N b L : ℕ} {z η : ℚ} {c : ℕ → ℚ}
    (p : Segment T B f N b z L η c)
include p

theorem Segment.few : 100*(marked T B f N b z).card ≤ b :=
  (marked_bound c p.hl p.hb p.hz p.en p.size p.small p.clock p.span).le

theorem Segment.close :
    energy (T ×ˢ B) f 0 (fun _ => N) ≤ (b:ℚ)^2*z^2/10000 := by
  have one : (1:ℚ) ≤ L := by exact_mod_cast p.hl
  have bound : allowance b z L ≤ (b:ℚ)^2*z^2/10^10 := by
    unfold allowance
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have err : η ≤ 2^L*η := le_mul_of_one_le_left p.en (one_le_pow₀ (by norm_num))
  linarith only [p.clock 0 N (Nat.zero_le _) le_rfl,p.span N le_rfl,p.small,bound,err,
    show 0 ≤ (b:ℚ)^2*z^2 by positivity]

end Polylog.Motion

namespace Polylog.Anchor
open Finset Motion Quota Shared
variable {V : Type} [DecidableEq V]

def observed (Y₀ Y : Finset V) (order : List V) (f : ℕ → V × V → ℚ)
    (N K : ℕ) (ρ : ℚ) : Scene V where
  Y₀ := Y₀
  Y := Y
  order := order
  exc := (Y \ Y₀) ∪ marked Y₀ Y₀ f N (threshold K) ρ
  d₀ := fun u v => f 0 (u,v)
  d := fun u v => f N (u,v)
  h := density K
  b := threshold K
  ρ := ρ

theorem observed_valid {Y₀ Y : Finset V} {order : List V} {f : ℕ → V × V → ℚ}
    {N K L : ℕ} {ρ η : ℚ} {c : ℕ → ℚ} {G : Graph V} {B : ℚ}
    (p : Segment Y₀ Y₀ f N (threshold K) ρ L η c)
    (grows : Y₀ ⊆ Y) (arrive : 100*(Y \ Y₀).card ≤ threshold K)
    (ord : ∀ u, u ∈ order ↔ u ∈ Y₀)
    (old : Basic G B Y₀ 1 (fun u v => f 0 (u,v)))
    (cur : Basic G B Y 1 (fun u v => f N (u,v))) :
    let F := observed Y₀ Y order f N K ρ
    F.Valid G B ∧ F.Motion := by
  have fresh : 100*((Y \ Y₀).card:ℚ) ≤ threshold K := by exact_mod_cast arrive
  have reg (u) (hy : u ∈ Y) (h : u ∉ (observed Y₀ Y order f N K ρ).exc) : u ∈ Y₀ := by
    by_contra bad
    exact h (mem_union_left _ (mem_sdiff.mpr ⟨hy,bad⟩))
  refine ⟨⟨old,cur,ord,grows,?_,reg,?_,p.hz,?_,le_rfl,?_⟩,?_⟩
  · exact (le_div_iff₀ (by norm_num : (0:ℚ) < 100)).mpr (by simpa [observed,mul_comm] using fresh)
  · have bound : 100*((observed Y₀ Y order f N K ρ).exc.card) ≤ 2*threshold K := by
      have few := p.few
      have := card_union_le (Y \ Y₀) (marked Y₀ Y₀ f N (threshold K) ρ)
      simp only [observed]
      omega
    apply (le_div_iff₀ (by norm_num : (0:ℚ) < 100)).mpr
    rw [mul_comm]
    simp only [observed] at bound ⊢
    exact_mod_cast bound
  · simp only [observed]
    exact_mod_cast p.hb
  · intro u hu h
    exact unmarked (reg u hu h) (fun hm => h (mem_union_right _ hm)) le_rfl
  · have close := p.close
    rw [energy,sum_product] at close
    exact close

end Polylog.Anchor

