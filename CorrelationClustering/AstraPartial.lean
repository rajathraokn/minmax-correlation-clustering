import CorrelationClustering.AstraSize
import CorrelationClustering.AstraDenominator
import CorrelationClustering.AstraGrid
import Mathlib.Data.Nat.Factorial.Basic

namespace CorrelationClustering.Astra
variable {V : Type*}

def Scaled (D M : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, |z| ≤ (M : ℤ) * D ∧ x * D = z

/-- All partial sums of ring fractions can use one denominator. -/
theorem ring_sum (T : Finset V) (n : ℕ) (size : T.card ≤ n) (f : V → ℚ)
    (form : ∀ v ∈ T, ∃ a b c : ℕ, a ≤ 1 ∧ b ≤ c ∧ c ≤ n ∧
      f v = a - (b : ℚ)/c) :
    Scaled n.factorial n (∑ v ∈ T, f v) := by
  classical
  let D := n.factorial
  have one (v) : ∃ z : ℤ, |z| ≤ (D : ℤ) ∧ (v ∈ T → f v * D = z) := by
    by_cases h : v ∈ T
    · obtain ⟨a,b,c,ha,bc,cn,e⟩ := form v h
      by_cases zero : c = 0
      · refine ⟨↑(a*D),?_,by simp [e,zero]⟩
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.mul_le_mul_right D ha |>.trans_eq (one_mul _)
      obtain ⟨k,hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero zero) cn
      have prod : D = c*k := hk
      have left : a*D ≤ D := (Nat.mul_le_mul_right D ha).trans_eq (one_mul D)
      have right : b*k ≤ D := (Nat.mul_le_mul_right k bc).trans_eq prod.symm
      refine ⟨(↑(a*D) : ℤ) - ↑(b*k),abs_le.mpr ⟨by omega,by omega⟩,?_⟩
      intro _
      rw [e,sub_mul,prod]
      push_cast
      rw [← mul_assoc ((b : ℚ) / c),div_mul_cancel₀ _ (by exact_mod_cast zero : (c : ℚ) ≠ 0)]
    exact ⟨0,by simp,fun hv => (h hv).elim⟩
  choose z hz using one
  refine ⟨∑ v ∈ T, z v,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ T, |z v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ T, (D : ℤ) := Finset.sum_le_sum (fun v _ => (hz v).1)
      _ = T.card * (D : ℤ) := by simp
      _ ≤ n * (D : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  · rw [Finset.sum_mul,Int.cast_sum]
    exact Finset.sum_congr rfl fun v hv => (hz v).2 hv

theorem score_partial [DecidableEq V] (d : V → V → ℚ) (U T : Finset V)
    (n : ℕ) (hu : U.card ≤ n) (ht : T.card ≤ n) (r t : ℚ) (h : 0 ≤ t) :
    Scaled n.factorial n (Grid.score d U T r t) := by
  apply ring_sum T n ht
  intro v _
  refine ⟨1,(Grid.ball d U (r-t) v).card,(Grid.ball d U (r+t) v).card,le_rfl,?_,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hu,by simp⟩
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw,le⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw,le.trans (by linarith)⟩

theorem center_partial [DecidableEq V] (bad outer : V → Finset V) (T : Finset V)
    (n : ℕ) (size : T.card ≤ n) (c : V)
    (sub : ∀ v ∈ T, bad v ⊆ outer v) (bound : ∀ v ∈ T, (outer v).card ≤ n) :
    Scaled n.factorial n (∑ v ∈ T, revealDelta (bad v) (outer v) c) := by
  apply ring_sum T n size
  intro v hv
  refine ⟨if c ∈ bad v then 1 else 0,if c ∈ outer v then (bad v).card else 0,
    (outer v).card,by split <;> decide,?_,bound v hv,?_⟩
  · split
    · exact Finset.card_le_card (sub v hv)
    · exact Nat.zero_le _
  · unfold revealDelta
    split_ifs <;> simp

namespace LP
/-- Each intermediate sum with the parent term included has bounded
numerator and denominator, in any traversal order of the tree edges. -/
theorem update_partial {J : Moments V} {pos : V → Finset V} {B : ℝ} {r D K : ℕ}
    {w : Col V → ℚ} (ok : Valid J pos B (r+1))
    (eq : Realizes J (fun c => w c) (r+1)) (hd : 0 < D) (grid : Encoded w (r+1) D)
    (F : Finset (Sym2 V)) (card : F.card + 1 ≤ K) (P : Finset (Sym2 V)) (sub : P ⊆ F) :
    ∃ E, 0 < E ∧ E ≤ D^K * K ∧ ∀ h : History V, h.length ≤ r → ∀ a b c d,
      Scaled E K (w (h,a,b,c,d) + ∑ e ∈ P, w (h ++ [e],a,b,c,d) / probability w e) := by
  have hk : 0 < K := by omega
  obtain ⟨E,he,le,g⟩ := child_encoding ok eq hd grid P
    (le_trans (Nat.succ_le_succ (Finset.card_le_card sub)) card)
  refine ⟨E,he,le,?_⟩
  intro h len a b c d
  obtain ⟨z,hz,val⟩ := g (h,a,b,c,d) len
  refine ⟨↑(K*z),?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_left K hz
  · unfold update at val
    have scaled := (div_eq_div_iff (by positivity : (K : ℚ) ≠ 0)
      (by positivity : (E : ℚ) ≠ 0)).mp val
    push_cast
    exact scaled.trans (mul_comm _ _)

/-- The sum implementation can add tree terms first, before the parent. -/
theorem sum_partial {D E K : ℕ} {u x : ℚ} (hd : 0 < D)
    (parent : OnGrid D u) (total : Scaled E K (u+x)) :
    Scaled (D*E) (K+1) x := by
  obtain ⟨a,le,rfl⟩ := parent
  obtain ⟨z,bound,eq⟩ := total
  refine ⟨z*D - (a : ℤ)*E,?_,?_⟩
  · calc
      _ ≤ |z*(D : ℤ)| + |(a : ℤ)*E| := abs_sub _ _
      _ ≤ K*(E : ℤ)*D + (D : ℤ)*E := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0 : ℤ) ≤ D),abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a : ℤ)*E)]
        exact add_le_add (mul_le_mul_of_nonneg_right bound (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity))
      _ = _ := by push_cast; ring
  · push_cast
    rw [← eq]
    field_simp
    ring

/-- All partial sums in a sparse inequality, including repeated columns. -/
theorem check_partial {r D n : ℕ} {w : Col V → ℚ} (hd : 0 < D) (grid : Encoded w r D)
    (ts : List (ℤ × Col V))
    (small : ∀ t ∈ ts, t.1.natAbs ≤ n+1 ∧ t.2.1.length ≤ r) :
    Scaled D (ts.length * (n+1)) (ts.map (fun t => (t.1 : ℚ) * w t.2)).sum := by
  induction ts with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨size,len⟩ := small t List.mem_cons_self
    obtain ⟨a,ha,eq⟩ := grid t.2 len
    obtain ⟨z,bound,scaled⟩ := ih (fun u hu => small u (List.mem_cons_of_mem _ hu))
    have cap : |t.1| ≤ (↑(n+1 : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast size
    refine ⟨t.1*a + z,?_,?_⟩
    · calc
        _ ≤ |t.1*(a : ℤ)| + |z| := abs_add_le _ _
        _ ≤ ↑(n+1 : ℕ) * (D : ℤ) + ↑(ts.length*(n+1)) * (D : ℤ) := by
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg a : (0 : ℤ) ≤ a)]
          exact add_le_add (mul_le_mul cap (by exact_mod_cast ha) (by positivity) (by positivity)) bound
        _ = _ := by rw [List.length_cons]; push_cast; ring
    · simp only [List.map_cons,List.sum_cons,eq,add_mul,scaled,Int.cast_add,Int.cast_mul,
        Int.cast_natCast]
      rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- A path records only the table transformations. The index i is the
number of recursive steps and the other index is the remaining depth. -/
inductive TableAt [DecidableEq V] (n r : ℕ) (initial : Col V → ℚ) :
    ℕ → ℕ → (Col V → ℚ) → Prop
  | start : TableAt n r initial 0 r initial
  | light {i s w} : TableAt n r initial i (s+1) w → TableAt n r initial (i+1) s w
  | heavy {i s w} (qs : List V) : TableAt n r initial i (s+1) w →
      1 < qs.toFinset.card → qs.toFinset.card ≤ n →
      TableAt n r initial (i+1) s (update w (tree w qs) qs.toFinset.card)

theorem path_bits [DecidableEq V] {n r b i s D : ℕ} {initial w : Col V → ℚ}
    {J : Moments V} {pos : V → Finset V} {B : ℝ} (hb : 0 ≤ B)
    (ok : Valid J pos B r) (eq : Realizes J (fun c => initial c) r)
    (hd : 0 < D) (bits : D ≤ 2^b) (grid : Encoded initial r D)
    (path : TableAt n r initial i s w) :
    ∃ (W : Moments V) (E a : ℕ), Valid W pos B s ∧ Realizes W (fun c => w c) s ∧
      0 < E ∧ E ≤ 2^a ∧ Encoded w s E ∧ a+1 ≤ (n+1)^i * (b+1) := by
  induction path with
  | start => exact ⟨J,D,b,ok,eq,hd,bits,grid,by simp⟩
  | light _ ih =>
    obtain ⟨W,E,a,valid,realized,he,le,g,cap⟩ := ih
    refine ⟨W,E,a,⟨valid.base,fun h l => valid.next h (by omega),
      fun h l => valid.joint h (by omega)⟩,fun h l => realized h (by omega),he,le,
      fun c l => g c (Nat.le_succ_of_le l),cap.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  | heavy qs _ many size ih =>
    obtain ⟨W,E,a,valid,realized,he,le,g,cap⟩ := ih
    have ne := Finset.card_pos.mp (show 0 < qs.toFinset.card by omega)
    obtain ⟨A,good,agree,_⟩ := child_spec hb valid realized qs ne
    obtain ⟨F,hF,bound,enc⟩ := child_bits valid realized he le g qs ne size
    refine ⟨A,F,n*(a+1),good,agree,hF,bound,enc,?_⟩
    rw [pow_succ',mul_assoc]
    exact (show n*(a+1)+1 ≤ (n+1)*(a+1) by nlinarith).trans (Nat.mul_le_mul_left _ cap)

#print axioms path_bits
#print axioms sum_partial
#print axioms check_partial
#print axioms update_partial
end LP

#print axioms score_partial
#print axioms center_partial
end CorrelationClustering.Astra
