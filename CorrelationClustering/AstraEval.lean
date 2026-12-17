import CorrelationClustering.AstraQuery
import CorrelationClustering.AstraPartial
import CorrelationClustering.AstraGridSize

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

abbrev Price (V : Type*) := ℕ → Finset V → ℚ → ℕ → (Col V → ℚ) → ℕ → ℕ

/-- The second component sums a specified local charge over the calls
actually made. A constant charge of one counts calls including leaves. -/
def evalReads (xs : List V) (B : ℕ) (price : Price V) :
    ℕ → Finset V → ℚ → ℕ → Query V → Result V
  | 0, S, D, Z, w => (id,price 0 S D Z (values w) 0)
  | r+1, S, D, Z, w =>
    let k := rounds xs.length
    let μ : ℚ := 1 / (128 * Z)
    let t : ℚ := 1 / (524288 * k * Z)
    let tab := readMatrix xs w
    let d := tab.1
    layer xs d S D μ (μ/256) t k (threshold B Z r)
      (fun P => evalReads xs B price r P t (lightZ k Z) w)
      (fun H qs =>
        let K := qs.toFinset.card
        let tr := fastTree xs d qs
        (evalReads xs B price r H (1/K) (heavyZ k Z) (queryStep w d tr.1 K),tr.2))
      (fun g => price (r+1) S D Z (values w) (tab.2+g))

def evaluate (xs : List V) (B : ℕ) (price : Price V) (s : ℕ) (S : Finset V) (D : ℚ)
    (Z : ℕ) (w : Col V → ℚ) :=
  evalReads xs B price s S D Z (fun c => (w c,1))

def Bounded (n r : ℕ) (initial : Col V → ℚ) (price : Price V) (C : ℕ) :=
  ∀ i s S D Z w, i+s = r → D ≤ 1 → ScaleAt n r i Z → TableAt n r initial i s w →
    ∀ u ≤ n^2 * (6*n+2)^r + (gridCap n (rounds n) ⌊D / (32 * (1 / (128 * (Z : ℚ))))⌋₊ +
      dataCap n (rounds n)), price s S D Z w u ≤ C

theorem inverse_le (n : ℕ) : 1 / (n : ℚ) ≤ 1 := by
  by_cases z : n = 0
  · simp [z]
  have h : (1 : ℚ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero z
  exact (div_le_iff₀ (by linarith : 0 < (n : ℚ))).mpr (by rw [one_mul]; exact h)

theorem calls_bound (n d C : ℕ) :
    C + n * ((n+2)^d * C) + (n+2)^d * C ≤ (n+2)^(d+1)*C := by
  have h : C ≤ (n+2)^d*C := Nat.le_mul_of_pos_left _ (by positivity)
  rw [pow_succ']
  nlinarith

theorem evaluate_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (B r : ℕ) (initial : Col V → ℚ) (price : Price V) (C : ℕ)
    (localBound : Bounded vs.length r initial price C)
    (s i : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (w : Col V → ℚ)
    (read : Query V) (val : values read = w)
    (cost : ∀ c, (read c).2 ≤ (6*vs.length+2)^i)
    (depth : i+s = r) (hd : D ≤ 1) (scale : ScaleAt vs.length r i Z)
    (path : TableAt vs.length r initial i s w) :
    (evalReads vs B price s S D Z read).1 = program vs B (rounds vs.length) s S D Z w ∧
    (evalReads vs B price s S D Z read).2 ≤ (vs.length+2)^s * C := by
  induction s generalizing i S D Z w read with
  | zero =>
    simp only [evalReads,program,pow_zero,one_mul,val]
    exact ⟨trivial,localBound i 0 S D Z w depth hd scale path _ (Nat.zero_le _)⟩
  | succ s ih =>
    let k := rounds vs.length
    let μ : ℚ := 1 / (128 * Z)
    let t : ℚ := 1 / (524288 * k * Z)
    have ht : t ≤ 1 := by
      simpa [t] using inverse_le (524288*k*Z)
    let f := fun P => program vs B k s P t (lightZ k Z) w
    let g := fun H (qs : List V) =>
      let K := qs.toFinset.card
      program vs B k s H (1/K) (heavyZ k Z) (update w (tree w qs) K)
    have lightCost (c) : (read c).2 ≤ (6*vs.length+2)^(i+1) :=
      (cost c).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have cap := (readMatrix_le vs read _ cost).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show i ≤ r by omega)))
    have step := layer_spec all nd (distance w) S D μ (μ/256) t k (threshold B Z s)
      (fun P => evalReads vs B price s P t (lightZ k Z) read)
      (fun H qs =>
        let K := qs.toFinset.card
        (evalReads vs B price s H (1/K) (heavyZ k Z)
          (queryStep read (distance w) (tree w qs) K),(fastTree vs (distance w) qs).2))
      (fun g => price (s+1) S D Z w ((readMatrix vs read).2+g)) ((vs.length+2)^s * C) C f g
      (fun P => ih (i+1) P t _ w read val lightCost (by omega) ht scale.left path.light)
      (by
        intro H qs many len
        have size := (List.toFinset_card_le qs).trans len
        have h := ih (i+1) H (1 / (qs.toFinset.card : ℚ)) (heavyZ k Z) _
          (queryStep read (distance w) (tree w qs) qs.toFinset.card)
          (by rw [← val,query_eq]) (by
            intro c
            rw [pow_succ']
            exact query_le read _ _ _ _ _ ((tree_size w qs).trans size)
              (Nat.one_le_pow _ _ (by omega)) cost c)
          (by omega) (inverse_le _) scale.right (path.heavy qs many size)
        exact ⟨h.1,h.2,fastTree_count all _ _ len⟩)
      (fun z hz => localBound _ _ _ _ _ _ depth hd scale path _ (Nat.add_le_add cap hz))
    simp only [evalReads,readMatrix_eq all,val,program,fastTree_eq all]
    exact ⟨step.1,step.2.trans (calls_bound _ _ _)⟩

theorem root_eval (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (B r : ℕ)
    (w : Col V → ℚ) (price : Price V) (C : ℕ) (bound : Bounded vs.length r w price C) :
    let Z := (rootA vs.length r)^2
    let out := evaluate vs B price r vs.toFinset 1 Z w
    out.1 = program vs B (rounds vs.length) r vs.toFinset 1 Z w ∧
    out.2 ≤ (vs.length+2)^r * C :=
  evaluate_spec all nd B r w price C bound r 0 _ _ _ w (fun c => (w c,1)) rfl
    (by simp) (zero_add _) le_rfl .start .start

theorem call_count (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (B r : ℕ) (w : Col V → ℚ) :
    (evaluate vs B (fun _ _ _ _ _ _ => 1) r vs.toFinset 1 ((rootA vs.length r)^2) w).2 ≤
      (vs.length+2)^r := by
  simpa only [mul_one] using (root_eval all nd B r w (fun _ _ _ _ _ _ => 1) 1
    (by intro i s S D Z u _ _ _ _ _ _; exact le_rfl)).2

#print axioms evaluate_spec
#print axioms root_eval
#print axioms call_count
end CorrelationClustering.Astra.Exec
