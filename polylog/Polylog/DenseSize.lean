import Polylog.DenseSolver

namespace Polylog.Exact.Dense
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def fieldBits (h : ℕ) := 3*(h+h)+6
def vectorBits (n h : ℕ) := n*(2*fieldBits h+2)
def rowBits (n h : ℕ) := 2*vectorBits n h+1+fieldBits h
def inputBits (r n h : ℕ) := 2*(r*(2*rowBits n h+2))+1+vectorBits n h

theorem scalar_size {h : ℕ} {a : ℚ} (ht : Height h a) :
    (BinaryRational.encode a).length ≤ fieldBits h := by
  have b : NumBits (h+h) a := by
    refine ⟨Int.ofNat_le.mp ?_,ht.1.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right _ _))⟩
    rw [Int.natCast_natAbs]
    exact_mod_cast ht.numerator
  exact BinaryRational.encode_height b

theorem series_size {K : Type} {n L : ℕ} (e : Fin n ≃ K) (a : K → Word)
    (ht : ∀ j, (a j).length ≤ L) :
    (series e a).length ≤ n*(2*L+2) := by
  rw [series,← Fund.Packed.fields_eq]
  exact UnitBox.fields_ofFn _ (fun i => ht (e i))

theorem vector_size {K : Type} {n h : ℕ} (e : Fin n ≃ K) (a : K → ℚ)
    (ht : ∀ j, Height h (a j)) : (vector e a).length ≤ vectorBits n h :=
  series_size _ _ (fun j => scalar_size (ht j))

theorem linear_size {K : Type} {n h : ℕ} (e : Fin n ≃ K) (a : K → ℚ) (b : ℚ)
    (ha : ∀ j, Height h (a j)) (hb : Height h b) :
    (linear e a b).length ≤ rowBits n h := by
  rw [linear,pairBits_length]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (vector_size e a ha)) _) (scalar_size hb)

namespace Instance

theorem size (p : Instance) {h : ℕ} (ht : p.D.DenseHeight p.m h) :
    p.data.length ≤ inputBits p.nr (Fintype.card p.K) h := by
  have r := series_size p.d (fun i => linear p.e (p.A i) (p.rhs i))
    (fun i => linear_size _ _ _ (ht.1 i).2 (ht.1 i).1)
  have w := vector_size p.e p.price (fun j => ht.2.2 j.val)
  rw [data,dense,pairBits_length,← p.D.key_length p.m]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 r) _) w

theorem time_bound :
    ∃ (g : Word → Word) (M : PolyComputes g), ∀ p : Instance,
      g p.data = Shared.LP.Model.vectorCode p.coordinates ∧
      ∀ h, p.D.DenseHeight p.m h →
        M.time.eval p.data.length ≤ M.time.eval (inputBits p.nr (Fintype.card p.K) h) := by
  obtain ⟨g,⟨M⟩,eq⟩ := uniform
  exact ⟨g,M,fun p => ⟨eq p,fun _ ht => polynomial_monotone _ (p.size ht)⟩⟩

end Instance
end Polylog.Exact.Dense
