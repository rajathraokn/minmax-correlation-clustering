import CorrelationClustering.AstraRatTree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace CorrelationClustering.Astra.LP
variable {V : Type*}

/-- A common denominator controls every numerator as well. -/
def OnGrid (D : ℕ) (x : ℚ) : Prop := ∃ a : ℕ, a ≤ D ∧ x = a / (D : ℚ)

def Encoded (w : Col V → ℚ) (r D : ℕ) : Prop :=
  ∀ c : Col V, c.1.length ≤ r → OnGrid D (w c)

theorem OnGrid.enlarge {D E : ℕ} {x : ℚ} (h : OnGrid D x)
    (divides : D ∣ E) (he : 0 < E) : OnGrid E x := by
  obtain ⟨a,le,rfl⟩ := h
  obtain ⟨k,rfl⟩ := divides
  have hk : 0 < k := Nat.pos_of_mul_pos_left he
  refine ⟨a*k,Nat.mul_le_mul_right k le,?_⟩
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (k : ℚ) ≠ 0)]

theorem quotient_grid {D b : ℕ} {x : ℚ} (hd : 0 < D) (h : OnGrid D x)
    (le : x ≤ b / (D : ℚ)) : OnGrid (max 1 b) (x / (b / (D : ℚ))) := by
  obtain ⟨a,_,rfl⟩ := h
  have hd' : 0 < (D : ℚ) := by positivity
  have ab : a ≤ b := by exact_mod_cast (div_le_div_iff_of_pos_right hd').mp le
  by_cases z : b = 0
  · exact ⟨0,Nat.zero_le _,by simp [z]⟩
  rw [max_eq_right (by omega : 1 ≤ b)]
  exact ⟨a,ab,div_div_div_cancel_right₀ hd'.ne' _ _⟩

theorem mean_grid {ι : Type*} (F : Finset ι) (D K : ℕ) (card : F.card+1 ≤ K)
    {x : ℚ} {f : ι → ℚ} (hx : OnGrid D x) (hf : ∀ e ∈ F, OnGrid D (f e)) :
    OnGrid (D*K) ((x + ∑ e ∈ F, f e) / K) := by
  classical
  obtain ⟨a,ha,ex⟩ := hx
  have get (e : ι) : ∃ n : ℕ, n ≤ D ∧ (e ∈ F → f e = n / (D : ℚ)) := by
    by_cases h : e ∈ F
    · obtain ⟨n,hn,eq⟩ := hf e h
      exact ⟨n,hn,fun _ => eq⟩
    exact ⟨0,Nat.zero_le _,fun he => (h he).elim⟩
  choose n hn using get
  refine ⟨a + ∑ e ∈ F, n e,?_,?_⟩
  · calc
      _ ≤ D + ∑ _e ∈ F, D := Nat.add_le_add ha (Finset.sum_le_sum fun e _ => (hn e).1)
      _ = D * (F.card+1) := by simp; ring
      _ ≤ _ := Nat.mul_le_mul_left _ card
  · rw [ex,Finset.sum_congr rfl (fun e he => (hn e).2 he),← Finset.sum_div,
      ← add_div]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem history_bound {J : Moments V} {pos : V → Finset V} {B : ℝ} {r : ℕ}
    (ok : Valid J pos B (r+1)) (h : History V) (len : h.length ≤ r)
    (e : Sym2 V) (x y : V) : (J (h ++ [e])).sep x y ≤ (J []).edgeSep e := by
  induction h with
  | nil =>
    induction e using Sym2.ind with
    | h a b =>
      rw [List.nil_append,ok.next [] (by simp),(J []).swap]
      exact (J []).le_sep _ _ _ _
  | cons c h ih =>
    induction c using Sym2.ind with
    | h a b =>
      have short : (h ++ [e]).length < r+1 := by simp at len ⊢; omega
      rw [List.cons_append,ok.next _ short]
      exact ((J (h ++ [e])).le_sep x y a b).trans (ih (by simp at len; omega))

/-- The numerators of tree probabilities are shared across all child
entries. With K roots their product costs at most K times the bit length
of the parent denominator, plus the bits of K. -/
theorem child_encoding {J : Moments V} {pos : V → Finset V} {B : ℝ} {r D K : ℕ}
    {w : Col V → ℚ} (ok : Valid J pos B (r+1))
    (eq : Realizes J (fun c => w c) (r+1)) (hd : 0 < D) (grid : Encoded w (r+1) D)
    (F : Finset (Sym2 V)) (card : F.card + 1 ≤ K) :
    ∃ E, 0 < E ∧ E ≤ D^K * K ∧ Encoded (update w F K) r E := by
  have probs (e : Sym2 V) : OnGrid D (probability w e) := by
    induction e using Sym2.ind with
    | h a b =>
      simp only [probability,Sym2.lift_mk]
      rcases le_total (distance w a b) (distance w b a) with le | le
      · rw [min_eq_left le]; exact grid ([],a,b,a,b) (Nat.zero_le _)
      · rw [min_eq_right le]; exact grid ([],b,a,b,a) (Nat.zero_le _)
  unfold OnGrid at probs
  choose b hb using probs
  let P := ∏ e ∈ F, max 1 (b e)
  have hp : 0 < P := Finset.prod_pos fun _ _ => by omega
  have hk : 0 < K := by omega
  refine ⟨D*P*K,by positivity,?_,?_⟩
  · apply Nat.mul_le_mul_right
    calc
      _ ≤ D * ∏ _e ∈ F, D := Nat.mul_le_mul_left _ (Finset.prod_le_prod'
        fun e _ => max_le hd (hb e).1)
      _ = D^(F.card+1) := by simp [pow_succ']
      _ ≤ D^K := Nat.pow_le_pow_right hd card
  rintro ⟨h,a,c,x,y⟩ len
  change h.length ≤ r at len
  apply mean_grid F (D*P) K card
  · exact (grid (h,a,c,x,y) (Nat.le_succ_of_le len)).enlarge (dvd_mul_right _ _) (by positivity)
  intro e he
  have short : (h ++ [e]).length ≤ r+1 := by simpa using len
  have le : w (h ++ [e],a,c,x,y) ≤ probability w e := by
    have hh : (J (h ++ [e])).S a c x y = (w (h ++ [e],a,c,x,y) : ℝ) := eq _ short _ _ _ _
    rw [← Rat.cast_le (K := ℝ),← hh,probability_eq eq]
    exact ((J (h ++ [e])).le_sep a c x y).trans (history_bound ok h len e a c)
  rw [(hb e).2] at le ⊢
  have dvd : max 1 (b e) ∣ P := Finset.dvd_prod_of_mem _ he
  exact (quotient_grid hd (grid (h ++ [e],a,c,x,y) short) le).enlarge
    (dvd_mul_of_dvd_right dvd D) (by positivity)

/-- If all parent entries share D ≤ 2^b, one actual tree update is
representable on a common grid of size at most 2^(n*(b+1)). -/
theorem child_bits [DecidableEq V] {J : Moments V} {pos : V → Finset V}
    {B : ℝ} {r D b n : ℕ} {w : Col V → ℚ} (ok : Valid J pos B (r+1))
    (eq : Realizes J (fun c => w c) (r+1)) (hd : 0 < D) (bits : D ≤ 2^b)
    (grid : Encoded w (r+1) D) (qs : List V) (ne : qs.toFinset.Nonempty)
    (le : qs.toFinset.card ≤ n) :
    ∃ E, 0 < E ∧ E ≤ 2^(n*(b+1)) ∧
      Encoded (update w (tree w qs) qs.toFinset.card) r E := by
  obtain ⟨T,edges⟩ := tree_spec eq qs ne
  have card : (tree w qs).card + 1 ≤ qs.toFinset.card := by rw [← edges]; exact T.card_le
  obtain ⟨E,hE,bound,out⟩ := child_encoding ok eq hd grid _ card
  refine ⟨E,hE,bound.trans ?_,out⟩
  let K := qs.toFinset.card
  calc
    _ ≤ (2^b)^K * 2^K := Nat.mul_le_mul (Nat.pow_le_pow_left bits K) (Nat.lt_two_pow_self.le)
    _ = 2^(K*(b+1)) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ 2^(n*(b+1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le)

#print axioms child_encoding
#print axioms child_bits
end CorrelationClustering.Astra.LP
