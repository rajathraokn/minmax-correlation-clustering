import CorrelationClustering.AstraFloorGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def midpoint (m i : ℕ) :=
  let w := max m.size i.size
  let s := adc w m i 0
  let t := adc (w+1) s.1 s.1 1
  (t.1,s.2+t.2+2*w+2)

theorem midpoint_spec (m i : ℕ) :
    midpoint m i = (2*(m+i)+1,4*max m.size i.size+3) := by
  let w := max m.size i.size
  have a : m < 2^w := Nat.size_le.mp (le_max_left _ _)
  have b : i < 2^w := Nat.size_le.mp (le_max_right _ _)
  have c : m+i < 2^(w+1) := by rw [pow_succ]; omega
  unfold w at *
  simp only [midpoint,adc_spec _ _ _ 0 a b (by decide),add_zero,
    adc_spec _ _ _ 1 c c (by decide),Prod.mk.injEq]
  omega

def neighbors (j : ℕ) :=
  let w := j.size+1
  let l := combine w j (-1)
  let r := combine w j 1
  ((l.1,r.1),l.2+r.2+w)

theorem neighbors_spec (j : ℕ) :
    (neighbors j).1 = ((j : ℤ)-1,(j : ℤ)+1) ∧ (neighbors j).2 ≤ 5*j.size+7 := by
  have x : (j : ℤ).natAbs < 2^(j.size+1) := Nat.size_le.mp (by simp)
  obtain ⟨eq,a⟩ := combine_spec _ _ (-1) x (by simp)
  obtain ⟨e,b⟩ := combine_spec _ _ 1 x (by simp)
  simp only [neighbors,eq,e,sub_eq_add_neg]
  exact ⟨trivial,by omega⟩

def atTick (j L : ℕ) : ℚ := (j : ℚ)/L

theorem midpoint_eq (m i L : ℕ) :
    atTick (midpoint m i).1 L = Grid.mid (8*m*(1/(L : ℚ))) (1/L) i := by
  rw [midpoint_spec]
  simp only [atTick,Grid.mid]
  push_cast
  ring

theorem midpoint_range (m i L : ℕ) (hi : i < m) :
    let D : ℚ := 8*m*(1/(L : ℚ))
    let r := atTick (midpoint m i).1 L
    D/4 ≤ r ∧ r ≤ D/2 := by
  have step : (i : ℚ)+1 ≤ m := by exact_mod_cast hi
  have t : 0 ≤ 1/(L : ℚ) := by positivity
  have u := mul_le_mul_of_nonneg_right step t
  have v := mul_nonneg (Nat.cast_nonneg i) t
  dsimp only
  rw [midpoint_eq,Grid.mid]
  constructor <;> linarith

#print axioms midpoint_spec
#print axioms neighbors_spec
#print axioms midpoint_range
end CorrelationClustering.Astra.Exec.Bits.Radial
