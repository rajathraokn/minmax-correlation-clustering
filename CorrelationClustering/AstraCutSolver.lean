import CorrelationClustering.AstraCutStep
import CorrelationClustering.AstraExtraction
import Mathlib.Tactic.Abel

namespace CorrelationClustering.Astra.LP.Cut
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def limit (n : ℕ) := 4*(n+1)
def start (κ : Type*) [Fintype κ] [DecidableEq κ] : State κ :=
  ⟨(limit (Fintype.card κ) : ℚ)⁻¹ • (1 : Mat κ),0⟩

theorem limit_pos (n : ℕ) : 0 < (limit n : ℚ) := by unfold limit; positivity

theorem initial (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Valid (start κ).P ∧
    (start κ).P.det = ((limit (Fintype.card κ) : ℚ)^Fintype.card κ)⁻¹ ∧
    ∀ x : Vec κ, (∀ j, |x j| ≤ 2) → (start κ).inside x := by
  let L : ℚ := limit (Fintype.card κ)
  have hL : 0 < L := limit_pos _
  have det : (start κ).P.det = (L^Fintype.card κ)⁻¹ := by
    simp [start,det_smul,L]
  refine ⟨⟨by simp [start],?_,det.symm ▸ (by positivity : 0 < (L^Fintype.card κ)⁻¹)⟩,det,?_⟩
  · intro x ne
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact ne (funext h)
    simp only [energy,start,smul_mulVec_assoc,one_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hL) (Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩)
  · intro x hx
    simp only [State.inside,start,sub_zero,energy,smul_mulVec_assoc,one_mulVec,
      dotProduct_smul,smul_eq_mul]
    apply (inv_mul_le_iff₀ hL).mpr
    calc
      _ ≤ ∑ _j : κ, (4:ℚ) := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨a,b⟩ := abs_le.mp (hx j)
        nlinarith
      _ ≤ L * 1 := by simp [L,limit]; linarith

def Ball (x : Vec κ) (R : ℕ) (z : Vec κ) := ∀ j, |z j - x j| ≤ 1/(R:ℚ)

theorem ball_axis (S : State κ) (ok : Valid S.P) (x : Vec κ) (R : ℕ) (hr : 0 < R)
    (keep : ∀ z, Ball x R z → S.inside z) (i : κ) :
    energy S.P (Pi.single i 1) ≤ (R:ℚ)^2 := by
  let v : Vec κ := Pi.single i 1
  let u := x-S.c
  let t := 1/(R:ℚ)
  have ht : 0 < t := by unfold t; positivity
  have axis (j : κ) : |(t • v) j| ≤ t := by
    by_cases h : j = i
    · simp [v,h,abs_of_pos ht]
    simpa [v,Pi.single_apply,h] using ht.le
  have plus := keep (x+t • v) (fun j => by simpa [Ball,t] using axis j)
  have minus := keep (x-t • v) (fun j => by simpa [Ball,t] using axis j)
  have e1 : energy S.P (u - (-t) • v) ≤ 1 := by
    rw [neg_smul,sub_neg_eq_add,show u + t • v = x+t • v-S.c by unfold u; abel]
    exact plus
  have e2 : energy S.P (u - t • v) ≤ 1 := by
    rw [show u - t • v = x-t • v-S.c by unfold u; abel]
    exact minus
  rw [shift ok.symm u v _ _ rfl] at e1 e2
  have cap : t^2 * energy S.P v ≤ 1 := by
    have nonneg := ok.nonneg u
    rw [energy,dotProduct_comm v]
    linarith
  change energy S.P v ≤ _
  rw [show t = 1/(R:ℚ) by rfl,one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at cap
  exact cap

theorem ball_entries (S : State κ) (ok : Valid S.P) (x : Vec κ) (R : ℕ) (hr : 0 < R)
    (keep : ∀ z, Ball x R z → S.inside z) (i j : κ) : |S.P i j| ≤ (R:ℚ)^2 := by
  let u : Vec κ := Pi.single i 1
  let v : Vec κ := Pi.single j 1
  have ei : energy S.P u ≤ (R:ℚ)^2 := ball_axis S ok x R hr keep i
  have ej : energy S.P v ≤ (R:ℚ)^2 := ball_axis S ok x R hr keep j
  have cross : (S.P *ᵥ v) ⬝ᵥ u = S.P i j := by
    rw [dotProduct_comm]
    simp [u,v]
  have hi := ok.nonneg (u - (1:ℚ) • v)
  have lo := ok.nonneg (u - (-1:ℚ) • v)
  rw [shift ok.symm u v _ _ rfl,cross,dotProduct_comm _ v] at hi lo
  change v ⬝ᵥ (S.P *ᵥ v) ≤ _ at ej
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem det_cap (P : Mat κ) (L : ℚ) (bound : ∀ i j, |P i j| ≤ L) :
    P.det ≤ (Fintype.card κ).factorial * L^Fintype.card κ := by
  apply (le_abs_self _).trans
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have sign (s : Equiv.Perm κ) : |((Equiv.Perm.sign s : ℤ) : ℚ)| = 1 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.units_natAbs]
    norm_num
  calc
    _ ≤ ∑ _s : Equiv.Perm κ, ∏ _i : κ, L := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul,sign,one_mul,Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => bound _ _)
    _ = _ := by simp [Fintype.card_perm]

def block (n : ℕ) := 4096*(n+1)
def fuel (n R : ℕ) :=
  block n * (Nat.log 2 (n.factorial * (R^2 * limit n)^n) + 1)

theorem double (n : ℕ) : (2:ℚ) ≤ (1+step n/32)^block n := by
  have hp := (step_bounds n).1
  refine le_trans ?_ (one_add_mul_le_pow (a := step n/32) (by linarith) _)
  apply le_of_eq
  unfold block step
  push_cast
  field_simp
  ring

theorem exhausted (S : State κ) (ok : Valid S.P) (x : Vec κ) (R : ℕ) (hr : 0 < R)
    (keep : ∀ z, Ball x R z → S.inside z)
    (growth : (start κ).P.det * (1+step (Fintype.card κ)/32)^fuel (Fintype.card κ) R ≤ S.P.det) :
    False := by
  let n := Fintype.card κ
  let B := n.factorial * (R^2 * limit n)^n
  have high : (B : ℚ) < (1+step n/32)^fuel n R := by
    rw [fuel,pow_mul]
    exact lt_of_lt_of_le (show (B : ℚ) < 2^(Nat.log 2 B+1) by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
      (pow_le_pow_left₀ (by norm_num) (double n) _)
  have le := growth.trans (det_cap _ _ (ball_entries S ok x R hr keep))
  rw [(initial κ).2.1,inv_mul_le_iff₀ (pow_pos (limit_pos _) _)] at le
  apply not_le_of_gt high
  refine le.trans (le_of_eq ?_)
  unfold B n
  push_cast
  rw [mul_pow]
  ring

#print axioms initial
#print axioms exhausted
end CorrelationClustering.Astra.LP.Cut

namespace CorrelationClustering.Astra.LP.Cut
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Stop on an accepted center. Each unsuccessful iteration makes one
central cut. At exhaustion report failure without any further test. -/
def loop (sep : Vec κ → Option (Vec κ)) : ℕ → State κ → Option (Vec κ)
  | 0, _ => none
  | k+1, S =>
    match sep S.c with
    | none => some S.c
    | some a => if a = 0 then none else loop sep k (advance S a)

theorem sound (sep : Vec κ → Option (Vec κ)) (k : ℕ) (S : State κ) (z : Vec κ)
    (out : loop sep k S = some z) : sep z = none := by
  induction k generalizing S with
  | zero => simp [loop] at out
  | succ k ih =>
    rw [loop] at out
    split at out
    next h => rwa [← Option.some.inj out]
    next a h =>
      split at out
      · contradiction
      exact ih _ out

theorem progress (sep : Vec κ → Option (Vec κ)) (x : Vec κ) (R : ℕ)
    (cut : ∀ c a, sep c = some a → ∀ z, Ball x R z → 0 < a ⬝ᵥ (z-c))
    (k : ℕ) (S : State κ) (ok : Valid S.P) (keep : ∀ z, Ball x R z → S.inside z)
    (miss : loop sep k S = none) :
    ∃ T : State κ, Valid T.P ∧ (∀ z, Ball x R z → T.inside z) ∧
      S.P.det * (1+step (Fintype.card κ)/32)^k ≤ T.P.det := by
  induction k generalizing S with
  | zero => exact ⟨S,ok,keep,by simp⟩
  | succ k ih =>
    rw [loop] at miss
    split at miss
    next => contradiction
    next a h =>
      have ne : a ≠ 0 := by
        intro e
        have bad := cut _ a h x (fun j => by simp)
        simp [e] at bad
      rw [if_neg ne] at miss
      obtain ⟨valid,grow,inside⟩ := advance_spec S a ok ne
      obtain ⟨T,ht,retain,rate⟩ := ih _ valid
        (fun z hz => inside z (keep z hz) (cut _ a h z hz).le) miss
      refine ⟨T,ht,retain,?_⟩
      rw [pow_succ',← mul_assoc]
      have ht := (step_bounds (Fintype.card κ)).1
      exact le_trans (mul_le_mul_of_nonneg_right grow (by positivity)) rate

theorem complete (sep : Vec κ → Option (Vec κ)) (x : Vec κ) (R : ℕ) (hr : 0 < R)
    (center : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (cut : ∀ c a, sep c = some a → ∀ z, Ball x R z → 0 < a ⬝ᵥ (z-c)) :
    (loop sep (fuel (Fintype.card κ) R) (start κ)).isSome := by
  have keep (z : Vec κ) (hz : Ball x R z) : (start κ).inside z := by
    apply (initial κ).2.2
    intro i
    have le : 1/(R:ℚ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast hr
    obtain ⟨a,b⟩ := abs_le.mp ((hz i).trans le)
    obtain ⟨c,d⟩ := center i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  cases h : loop sep (fuel (Fintype.card κ) R) (start κ) with
  | some z => rfl
  | none =>
    obtain ⟨T,ok,retain,grow⟩ := progress sep x R cut _ _ (initial κ).1 keep h
    exact (exhausted T ok x R hr retain grow).elim

#print axioms sound
#print axioms complete
end CorrelationClustering.Astra.LP.Cut

namespace CorrelationClustering.Astra.LP.Cut
open Matrix Face
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A positive integer radius denominator, including the zero-dimensional case. -/
def radiusDen (m n M : ℕ) :=
  2 * pivotDen n M * (pivotGain n M + 1) * pivotGain n M ^ m * (n*M+1)

theorem radius_pos (m n M : ℕ) (hM : 1 ≤ M) : 0 < radiusDen m n M := by
  have hd : 0 < pivotDen n M := one_le_pivotDen _ _
  have hg : 0 < pivotGain n M := one_le_pivotGain _ _ hM
  unfold radiusDen
  positivity

theorem radius_le (m n M : ℕ) (hn : 0 < n) (hM : 1 ≤ M) :
    1/(radiusDen m n M : ℚ) ≤ weakRadius m n M := by
  have hd : (0 : ℚ) < pivotDen n M := by exact_mod_cast one_le_pivotDen n M
  have hg : (0 : ℚ) < pivotGain n M := by exact_mod_cast one_le_pivotGain n M hM
  unfold radiusDen weakRadius weakPrecision
  push_cast
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem thick (A : Matrix ι κ ℤ) (b : ι → ℤ) (M m : ℕ) (hM : 1 ≤ M)
    (bound : ∀ i j, |A i j| ≤ M) (x : Vec κ) (hx : ∀ i, 0 ≤ rowSlack A b x i)
    (z : Vec κ) (hz : Ball x (radiusDen m (Fintype.card κ) M) z) :
    ∀ i, -weakPrecision m (Fintype.card κ) M ≤ rowSlack A b z i := by
  apply ball_weak A b M bound x z _ (weakPrecision_pos _ _ _ hM).le hx
  intro j
  exact (hz j).trans (radius_le _ _ _ (Fintype.card_pos_iff.mpr ⟨j⟩) hM)

def separate (A : Matrix ι κ ℤ) (b : ι → ℤ) (δ : ℚ) (is : List ι) (c : Vec κ) :=
  (is.find? (fun i => decide (rowSlack A b c i < -δ))).map
    (fun i j => (A i j : ℚ))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem clean (A : Matrix ι κ ℤ) (b : ι → ℤ) (δ : ℚ) (is : List ι)
    (all : ∀ i, i ∈ is) (c : Vec κ) (h : separate A b δ is c = none) :
    ∀ i, -δ ≤ rowSlack A b c i := by
  simp only [separate,Option.map_eq_none_iff,List.find?_eq_none,decide_eq_true_eq,
    not_lt] at h
  exact fun i => h i (all i)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem separates (A : Matrix ι κ ℤ) (b : ι → ℤ) (δ : ℚ) (is : List ι)
    (c a z : Vec κ) (h : separate A b δ is c = some a)
    (good : ∀ i, -δ ≤ rowSlack A b z i) : 0 < a ⬝ᵥ (z-c) := by
  unfold separate at h
  obtain ⟨i,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  have bad : rowSlack A b c i < -δ := by simpa using List.find?_some hit
  have diff := (rowSlack_add A b c (z-c) i)
  rw [show c + (z-c) = z by abel] at diff
  change 0 < ∑ j, (A i j : ℚ) * (z-c) j
  linarith [good i]

/-- Row enumeration is explicit. No arbitrary choice of a violated row. -/
def searchWeak (is : List ι) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) :=
  let m := Fintype.card ι
  let n := Fintype.card κ
  loop (separate A b (weakPrecision m n M) is) (fuel n (radiusDen m n M)) (start κ)

theorem weak_on (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (bound : ∀ i j, |A i j| ≤ M) (cube : InCube A b)
    (is : List (Bool × ι)) (all : ∀ i, i ∈ is) :
    WeakOn A b M (searchWeak is) := by
  intro s C d out m n good
  let δ := weakPrecision m n M
  let R := radiusDen m n M
  have cap (i j) : |C i j| ≤ M := by
    simpa [C] using paired_bound A s M bound i j
  constructor
  · intro z hz
    exact clean C d δ is all z (sound _ _ _ z hz)
  · rintro ⟨u,hu⟩
    have weak : good u := hu u (by
      intro j
      simp only [sub_self,abs_zero]
      exact div_nonneg (weakPrecision_pos m n M hM).le (by positivity))
    obtain ⟨x,feas⟩ := weak_exact_explicit C d M hM cap u weak
    have realSol : ∀ i, value (paired A s) (fun j => (x j : ℝ)) i ≤ target b s i := by
      apply (cast_iff _ _ _).mp
      intro i
      have h := (Rat.cast_le (K := ℝ)).mpr (feas i)
      simpa [C,d] using h
    have center (j : κ) : 0 ≤ x j ∧ x j ≤ 1 := by
      have h := cube _ ((paired_iff A b s _).mp realSol).1 j
      exact_mod_cast h
    have nonneg (i) : 0 ≤ rowSlack C d x i := sub_nonneg.mpr (feas i)
    apply complete (separate C d δ is) x R (radius_pos _ _ _ hM) center
    exact fun c a h z hz => separates C d δ is c a z h
      (thick C d M m hM cap x nonneg z hz)

#print axioms weak_on
end CorrelationClustering.Astra.LP.Cut

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def cuts (xs : List V) (r : ℕ) : WeakFamily xs r :=
  fun rs => Cut.searchWeak ([false,true].product (indices rs))

theorem cuts_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    WeakFor vs r (cuts vs r) pos neg := by
  intro B hb rs
  apply Cut.weak_on _ _ _ (by unfold height; exact Nat.mul_pos (by omega) (by omega))
    (dense_bound vs rs (rows_small all nd pos neg B r hb)) (dense_cube all nd pos neg B r hb)
  rintro ⟨q,i⟩
  exact List.mem_product.mpr ⟨by cases q <;> simp,indices_all _ _⟩

/-- All decisions are computed from the signed graph and depth. The
clustering code uses the faster integer checker, whose output agrees with
the bit-serial verifier. -/
def cluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  let xs := List.finRange n
  (checked (fromWeak xs r (cuts xs r)) G.pos G.neg).1

theorem cluster_spec {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (r : ℕ) (depth : 4/ε ≤ r) (q : Fin n → Fin n) :
    (G.maxCost (cluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q := by
  have all : ∀ x : Fin n, x ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have success := weak_succeeds all nd G.pos G.neg _ (cuts_spec all nd G.pos G.neg r)
  exact (checked_fin G _ success ε he depth q).1

theorem deterministic_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (cluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q :=
  cluster_spec G ε he _ (Nat.le_ceil _) q

#print axioms cuts_spec
#print axioms cluster_spec
#print axioms deterministic_fin
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.LP.Cut
open Exec Face

def radiusBits (m n M : ℕ) := ((n+1)*(M+1))*((3*n+5)*(m+2)+1)

theorem radius_bits (m n M : ℕ) (hM : 1 ≤ M) :
    radiusDen m n M ≤ 2^radiusBits m n M := by
  let B := (n+1)*(M+1)
  let e := (3*n+5)*(m+2)
  have size := weakPrecision_bits m n M hM
  rw [weakPrecision,one_div_one_div] at size
  have le : 2*pivotDen n M*(pivotGain n M+1)*pivotGain n M^m ≤ B^e := by
    unfold B e
    exact_mod_cast size
  have hi : n*M+1 ≤ B := by unfold B; nlinarith
  apply (Nat.mul_le_mul le hi).trans
  rw [← pow_succ]
  change B^(e+1) ≤ 2^(B*(e+1))
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

def fuelCap (m n M : ℕ) :=
  block n * (n*n + (radiusBits m n M*2 + limit n)*n + 1)

theorem fuel_bound (m n M : ℕ) (hM : 1 ≤ M) :
    fuel n (radiusDen m n M) ≤ fuelCap m n M := by
  have fac : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have cap := Nat.mul_le_mul fac (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_left (radius_bits m n M hM) 2)
    (Nat.lt_two_pow_self (n := limit n)).le) n)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add] at cap
  have le := Nat.log_mono_right (b := 2) cap
  rw [Nat.log_pow (by decide : 1 < 2)] at le
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)

open Rate in
theorem fuel_power {m n M B k : ℕ} (big : 4096 ≤ B)
    (hm : m ≤ B^k) (hn : n ≤ B^k) (hc : M ≤ B^k) :
    fuelCap m n M ≤ B^(6*k+18) := by
  have two : 2 ≤ B := by omega
  have smallC (x : ℕ) (h : x ≤ 4096) : x ≤ B^1 := small (by omega)
  have one : 1 ≤ B^0 := by simp
  have next := plus two hn one
  have a := times next (plus two hc one)
  have b := plus two (times (smallC 3 (by decide)) hn) (smallC 5 (by decide))
  have bits := times a (plus two (times b (plus two hm (smallC 2 (by decide)))) one)
  have width := plus two (times bits (small two)) (times (smallC 4 (by decide)) next)
  have out := times (times (small big) next)
    (plus two (plus two (times hn hn) (times width hn)) one)
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem total_cuts (n r : ℕ) :
    (n+1)*rowCap n r *
      fuelCap (2*rowCap n r) ((n^2+1)^r * n^4) (height n) ≤ (n+524288)^(28*r+136) := by
  let B := n+524288
  have two : 2 ≤ B := by unfold B; omega
  have base : n ≤ B^1 := Rate.small (by unfold B; omega)
  have one : 1 ≤ B^0 := by simp
  have asks := questions_power n r
  have rows : 2*rowCap n r ≤ B^(4*r+17) := by
    have le : rowCap n r ≤ B^(4*r+16) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans asks
    rw [show 4*r+17 = 1+(4*r+16) by omega]
    exact Rate.times (Rate.small two) le
  have cols : (n^2+1)^r * n^4 ≤ B^(4*r+17) := by
    have h := Rate.times (Rate.raise (Rate.plus two (Rate.raise base 2) one) r)
      (Rate.raise base 4)
    exact h.trans (Nat.pow_le_pow_right (by omega)
      (by rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega))
  have coeff : height n ≤ B^(4*r+17) :=
    (Rate.times (Rate.small (show n+3 ≤ B by unfold B; omega))
      (Rate.small (show n+1 ≤ B by unfold B; omega))).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  have h := fuel_power (by unfold B; omega : 4096 ≤ B) rows cols coeff
  exact (Rate.times asks h).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms radius_bits
#print axioms fuel_bound
#print axioms total_cuts
end CorrelationClustering.Astra.LP.Cut

namespace CorrelationClustering.Astra.LP.Cut
open Face

theorem fuelCap_mono {m n p q : ℕ} (hm : m ≤ p) (hn : n ≤ q) (M : ℕ) :
    fuelCap m n M ≤ fuelCap p q M := by
  unfold fuelCap block radiusBits limit
  gcongr

variable {V : Type*} [DecidableEq V]

/-- Every weak query on the same budget has the same dimensions, including
the rejected queries. Allow one full iteration budget per row tested. -/
def allowance (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  (indices rs).length * fuel (Fintype.card (Vars xs r))
    (radiusDen (Fintype.card (Bool × Ids rs)) (Fintype.card (Vars xs r)) (height xs.length))

theorem allowance_le (xs : List V) (pos neg : V → Finset V) (r B : ℕ) :
    allowance xs r (rows xs pos neg B r) ≤
    let n := xs.length
    rowCap n r * fuelCap (2*rowCap n r) ((n^2+1)^r * n^4) (height n) := by
  let rs := rows xs pos neg B r
  have size : rs.length ≤ rowCap xs.length r := rows_bound _ _ _ _ _
  have terms : Fintype.card (Bool × Ids rs) ≤ 2*rowCap xs.length r := by
    rw [Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (by simpa only [Ids,Fintype.card_coe] using
      (List.toFinset_card_le rs).trans size)
  have cols : Fintype.card (Vars xs r) ≤ (xs.length^2+1)^r * xs.length^4 := by
    simpa only [Vars,Fintype.card_coe] using
      (List.toFinset_card_le (columns xs r)).trans (columns_bound xs r)
  unfold allowance
  rw [indices_size]
  have hm : 1 ≤ height xs.length := by unfold height; exact Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_le_mul size ((fuel_bound _ _ _ hm).trans (fuelCap_mono terms cols _))

theorem all_budgets (xs : List V) (pos neg : V → Finset V) (r : ℕ) :
    ∑ B ∈ Finset.range (xs.length+1), allowance xs r (rows xs pos neg B r) ≤
      (xs.length+524288)^(28*r+136) := by
  refine le_trans (Finset.sum_le_sum (fun B _ => allowance_le xs pos neg r B)) ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,← mul_assoc]
  exact total_cuts xs.length r

#print axioms all_budgets
end CorrelationClustering.Astra.LP.Cut
