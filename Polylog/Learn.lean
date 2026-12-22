import Polylog.Project

/-! A primal separation algorithm. Trials need only a violation oracle.
Repetitions in the returned list are intentional. -/
namespace Polylog.Grid
open Finset
variable {A I : Type}

structure Trials (A I : Type) where
  b : I → ℚ
  g : I → A → ℚ

namespace Trials
variable (F : Trials A I) (S : Finset A)
def slack (i : I) (x : A → ℚ) := F.b i + dot S (F.g i) x
def Pass (x : A → ℚ) := ∀ i, 0 ≤ F.slack S i x

variable (ask : (A → ℚ) → Option I) (proj : (A → ℚ) → (A → ℚ)) (η : ℚ)

def run : ℕ → (A → ℚ) → (A → ℚ) ⊕ List I
  | 0, _ => .inr []
  | n+1, x =>
    match ask x with
    | none => .inl x
    | some i =>
      match run n (proj (shift x (F.g i) η)) with
      | .inl y => .inl y
      | .inr l => .inr (i :: l)

structure Oracle (K : Set (A → ℚ)) (m : ℕ) (G : ℚ) : Prop where
  pos : 0 < η
  grid : 0 < m
  fine : mesh m ≤ (η^2)^2
  box : ∀ x ∈ K, Box S x
  convex : ∀ x ∈ K, ∀ y ∈ K, mix (η^2) x y ∈ K
  norm : ∀ i, sq S (F.g i) ≤ G
  opt : ∀ u, ∃ q, Opt S m K u (proj u) q
  pass : ∀ x ∈ K, ask x = none → F.Pass S x
  fail : ∀ x ∈ K, ∀ i, ask x = some i → F.slack S i x ≤ 0

variable {F S ask proj η} {K : Set (A → ℚ)} {m : ℕ} {G : ℚ}

theorem run_spec (p : F.Oracle S ask proj η K m G) (n : ℕ) {x} (hx : x ∈ K) :
    match F.run ask proj η n x with
    | .inl z => z ∈ K ∧ F.Pass S z
    | .inr l => l.length = n ∧ ∀ y ∈ K,
      2*η*(l.map (fun i => F.slack S i y)).sum ≤
        dist S x y + n*η^2*(G + 2*S.card) := by
  induction n generalizing x with
  | zero =>
    simp only [run,List.length_nil,List.map_nil,List.sum_nil,mul_zero,Nat.cast_zero,
      zero_mul,add_zero,true_and]
    exact fun y _ => sum_nonneg fun _ _ => sq_nonneg _
  | succ n ih =>
    rw [run]
    cases e : ask x with
    | none => exact ⟨hx,p.pass x hx e⟩
    | some i =>
      let u := shift x (F.g i) η
      obtain ⟨q,hq⟩ := p.opt u
      have recRes := ih hq.mem
      cases h : F.run ask proj η n (proj u) with
      | inl z =>
        rw [h] at recRes
        simp only [u] at h
        simp only [h]
        exact recRes
      | inr l =>
        rw [h] at recRes
        simp only [u] at h
        simp only [h]
        refine ⟨congrArg Nat.succ recRes.1,fun y hy => ?_⟩
        have a := step (b := F.b i) hq p.grid (p.box y hy) p.pos p.fine
          (p.convex _ hq.mem _ hy) (p.norm i) (p.fail _ hx i e)
        simp only [List.map_cons,List.sum_cons,Nat.cast_succ]
        change dist S (proj u) y + 2*η*F.slack S i y ≤ _ at a
        linarith only [a,recRes.2 y hy]

/-- k² steps, step size 1/k and k² tangent intervals.
Failure gives a small uniform mixture over unscaled trial rows. -/
theorem separate {k : ℕ} (hk : 0 < k) {μ : ℚ}
    (p : F.Oracle S ask proj (1/k) K (k^2) G)
    (margin : G + 3*S.card < 2*k*μ) {x} (hx : x ∈ K) :
    match F.run ask proj (1/k) (k^2) x with
    | .inl z => z ∈ K ∧ F.Pass S z
    | .inr l => l.length = k^2 ∧ ∀ y ∈ K,
      (l.map (fun i => F.slack S i y)).sum < (l.length:ℚ)*μ := by
  have res := run_spec p (k^2) hx
  cases h : F.run ask proj (1/k) (k^2) x with
  | inl z => rw [h] at res; exact res
  | inr l =>
    rw [h] at res
    refine ⟨res.1,fun y hy => ?_⟩
    have pk : (0:ℚ) < k := by exact_mod_cast hk
    have bound := res.2 y hy
    rw [res.1,Nat.cast_pow]
    rw [Nat.cast_pow,show (k:ℚ)^2*(1/k)^2 = 1 by field_simp] at bound
    have a := diameter S (p.box _ hx) (p.box _ hy)
    apply (mul_lt_mul_iff_right₀ (show (0:ℚ) < 2*(1/k) by positivity)).mp
    rw [show (2:ℚ)*(1/k)*(k^2*μ) = 2*k*μ by field_simp]
    linarith only [margin,bound,a]

end Trials
end Polylog.Grid
