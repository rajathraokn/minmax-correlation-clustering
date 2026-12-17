import CorrelationClustering.AstraMixPrepare

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

def payList (z : Result V) (charge : ℕ) : Result V := (z.1,z.2+charge)

def runAt (xs : List V) (B : ℕ) (price : Price V) :
    ℕ → Finset V → ℚ → ℕ → Query V → Result V
  | 0, S, D, Z, w => (id,price 0 S D Z (values w) 0)
  | r+1, S, D, Z, w =>
    let k := rounds xs.length
    let μ : ℚ := 1 / (128 * Z)
    let t : ℚ := 1 / (524288 * k * Z)
    let tab := readMatrix xs w
    let d := tab.1
    layer xs d S D μ (μ/256) t k (threshold B Z r)
      (fun P => runAt xs B price r P t (lightZ k Z) w)
      (fun H qs =>
        let K := qs.toFinset.card
        let tr := fastTree xs d qs
        let a := prepare xs w d tr.1 K
        (payList (runAt xs B price r H (1/K) (heavyZ k Z) a.1) a.2,tr.2))
      (fun g => price (r+1) S D Z (values w) g + tab.2)

theorem runAt_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (B r : ℕ) (initial : Col V → ℚ) (price : Price V) (C : ℕ)
    (localBound : Bounded vs.length r initial price C)
    (safe : PathSafe vs.length r initial) (s i : ℕ) (S : Finset V) (D : ℚ) (Z : ℕ) (w : Col V → ℚ)
    (read : Query V) (val : values read = w)
    (cost : Budget read s (allowance vs.length r i))
    (depth : i+s = r) (hd : D ≤ 1) (scale : ScaleAt vs.length r i Z)
    (path : TableAt vs.length r initial i s w) :
    (runAt vs B price s S D Z read).1 = program vs B (rounds vs.length) s S D Z w ∧
    (runAt vs B price s S D Z read).2 + listCap vs.length ≤
      (vs.length+2)^s * (C + thresholdCap vs.length r) := by
  induction s generalizing i S D Z w read with
  | zero =>
    simp only [runAt,program,pow_zero,one_mul,val]
    exact ⟨trivial,Nat.add_le_add (localBound i 0 S D Z w depth hd scale path _ (Nat.zero_le _))
      ((Nat.le_add_left _ _).trans (matrix_power vs.length r))⟩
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
    let n := vs.length
    let W := C + thresholdCap n r
    have cap := matrix_le vs read (show i ≤ r by omega) cost
    have fee := (Nat.add_le_add_right cap (listCap n)).trans (matrix_power n r)
    have lightCost : Budget read s (allowance n r (i+1)) :=
      fun c hc => (cost c (Nat.le_succ_of_le hc)).trans (grow n r i)
    have step := layer_spec all nd (distance w) S D μ (μ/256) t k (threshold B Z s)
      (fun P => runAt vs B price s P t (lightZ k Z) read)
      (fun H qs =>
        let K := qs.toFinset.card
        let a := prepare vs read (distance w) (tree w qs) K
        (payList (runAt vs B price s H (1/K) (heavyZ k Z) a.1) a.2,
          (fastTree vs (distance w) qs).2))
      (fun g => price (s+1) S D Z w g + (readMatrix vs read).2)
      ((n+2)^s * W) (C + (readMatrix vs read).2) f g
      (by
        intro P
        obtain ⟨eq,h⟩ := ih (i+1) P t _ w read val lightCost (by omega) ht scale.left path.light
        exact ⟨eq,(Nat.le_add_right _ _).trans h⟩)
      (by
        intro H qs many len
        have size := (List.toFinset_card_le qs).trans len
        obtain ⟨v,a,b⟩ := prepare_spec all read w val (safe i _ w depth path) cost qs many size
        obtain ⟨eq,h⟩ := ih (i+1) H (1 / (qs.toFinset.card : ℚ)) (heavyZ k Z) _ _ v a
          (by omega) (inverse_le _) scale.right (path.heavy qs many size)
        exact ⟨eq,(Nat.add_le_add_left b _).trans h,fastTree_count all _ _ len⟩)
      (fun z hz => Nat.add_le_add (localBound _ _ _ _ _ _ depth hd scale path _
        (hz.trans (Nat.le_add_left _ _))) le_rfl)
    simp only [runAt,readMatrix_eq all,val,program,fastTree_eq all]
    refine ⟨step.1,(Nat.add_le_add_right step.2 _).trans ?_⟩
    apply le_trans _ (calls_bound n s W)
    unfold W n at *
    omega

#print axioms runAt_spec
end CorrelationClustering.Astra.Exec.Mix
