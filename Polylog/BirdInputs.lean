import Polylog.BirdHeight

namespace Polylog.Exact.SavedBird
open Matrix
variable {I K : Type} [Fintype I] [DecidableEq K] (T : Matrix I K ℤ) (c : I → ℤ)

def system : Option K → Matrix K K ℤ
  | none => Tᵀ * T
  | some j => (Tᵀ * T).updateCol j (Tᵀ *ᵥ c)

theorem system_bound {e : ℕ} (a : ∀ i j, |T i j| ≤ ((2^e:ℕ):ℤ))
    (b : ∀ i, |c i| ≤ ((2^e:ℕ):ℤ)) (w : Option K) (i j : K) :
    |system T c w i j| ≤ 2^(Fintype.card I + e*2) := by
  let m := Fintype.card I
  have le : m*(2^e)^2 ≤ 2^(m+e*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have gram : |(Tᵀ*T) i j| ≤ ((m*(2^e)^2:ℕ):ℤ) :=
    Gram.inner T (fun r => T r j) a (fun r => a r j) i
  apply le_trans _ (show ((m*(2^e)^2:ℕ):ℤ) ≤ 2^(Fintype.card I + e*2) by exact_mod_cast le)
  cases w with
  | none => exact gram
  | some k =>
    rw [system]
    by_cases h : j = k
    · subst k
      rw [Matrix.updateCol_self]
      exact Gram.inner T c a b i
    · rw [Matrix.updateCol_ne h]
      exact gram

theorem solve_stages {e : ℕ} (a : ∀ i j, |T i j| ≤ ((2^e:ℕ):ℤ))
    (b : ∀ i, |c i| ≤ ((2^e:ℕ):ℤ)) (ks : List K) (w : Option K)
    {k : ℕ} (hk : k ≤ ks.length) :
    Bounded ks.length (stage ks.length ((system T c w).submatrix ks.get ks.get).toArray k)
      (2^entries ks.length (Fintype.card I + e*2)) :=
  stage_bits _ (fun i j => system_bound T c a b w (ks.get i) (ks.get j)) hk

end Polylog.Exact.SavedBird

namespace Polylog.Shared.LP.Model
open Exact
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

/-- Every determinant used for reconstruction, including the common
denominator. All subsets are covered, even before proving full rank. -/
theorem recovery_stages {h : ℕ} (ht : D.DenseHeight m h)
    (s : Finset (D.Id m ⊕ D.Col m)) (w : Option (D.Col m)) (k : ℕ) :
    let ks := orderKeys (D.dataRows m)
    let T := (D.integral m).matrix s
    let c := (D.integral m).target s
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    k ≤ ks.length → SavedBird.Bounded ks.length
      (SavedBird.stage ks.length ((SavedBird.system T c w).submatrix ks.get ks.get).toArray k)
      (2^SavedBird.entries n (r+n+Clear.digits n h*2)) := by
  intro ks T c n r hk
  have sz := D.integral_size m ht
  have b := SavedBird.solve_stages T c (sz.matrix s) (sz.target s) ks w hk
  have e : Fintype.card (D.Id m ⊕ D.Col m) = r+n := by rw [Fintype.card_sum,Fintype.card_fin]
  rw [e] at b
  have len : n = ks.length := (D.key_length m).symm
  have eq : SavedBird.entries n (r+n+Clear.digits n h*2) =
      SavedBird.entries ks.length (r+n+Clear.digits n h*2) :=
    congrArg (fun l => SavedBird.entries l (r+n+Clear.digits n h*2)) len
  rw [eq]
  exact b

end Polylog.Shared.LP.Model
