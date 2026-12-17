import CorrelationClustering.AstraProgram
import CorrelationClustering.AstraLP

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

def zeroLabels (xs : List V) (w : Col V → ℚ) :=
  rep xs (fun x => xs.map (distance w x))

def roundArray (xs : List V) (w : Col V → ℚ) (B r : ℕ) :=
  if B = 0 then zeroLabels xs w
  else program xs B (rounds xs.length) r xs.toFinset 1 ((rootA xs.length r)^2) w

/-- Only use checked tables. If the solver never returns an accepted table,
the explicit fallback is the singleton partition. -/
def run (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  match search solver xs pos neg r with
  | none => id
  | some B => roundArray xs (solver (rows xs pos neg B r)) B r

def CompleteOn (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∀ B ≤ xs.length, (∃ w, check w (rows xs pos neg B r) = true) →
    accepted solver xs pos neg r B = true

noncomputable def multiplier (ε : ℝ) (r : ℕ) :=
  4 * (2097152 * (2 / (ε / (4*r)) + 1)^2)^r + 2

variable [Fintype V] {G : SignedGraph V} {J : Moments V} {w : Col V → ℚ} {r : ℕ}

theorem zero_spec (all : ∀ x, x ∈ vs) (eq : Realizes J (fun c => w c) r)
    (ok : Relaxation G J 0 r) : G.maxCost (zeroLabels vs w) = 0 := by
  have same (x y) : zeroLabels vs w x = zeroLabels vs w y ↔
      ∀ z, (J []).sep x z = (J []).sep y z := by
    rw [zeroLabels,rep_eq all,List.map_inj_left]
    simp only [all,true_implies,← distance_eq eq,Rat.cast_inj]
  refine Nat.eq_zero_of_le_zero (signed_loss ok _ 0 ?_ ?_)
  · intro x y e
    rw [(same x y).mp e y,JointSep.sep_self]; norm_num
  intro x
  apply Nat.le_zero.mpr
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hp,ne⟩ := Finset.mem_filter.mp hy
  have z : (J []).sep x y ≤ 0 := by
    simpa using (Finset.single_le_sum (f := (J []).sep x)
      (fun a _ => (J []).sep_nonneg x a) hp).trans (ok.valid.base x)
  apply ne
  apply (same y x).mpr
  intro a
  linarith [(J []).sep_triangle y x a,(J []).sep_triangle x y a,(J []).sep_comm x y]

theorem roundArray_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (B : ℕ)
    (eq : Realizes J (fun c => w c) r) (ok : Relaxation G J B r)
    (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r) :
    (G.maxCost (roundArray vs w B r) : ℝ) ≤ multiplier ε r * (vs.length : ℝ)^ε * B := by
  by_cases zero : B = 0
  · subst B
    simp [roundArray,zero_spec all eq ok]
  rw [roundArray,if_neg zero]
  have univ : vs.toFinset = Finset.univ := by ext; simp [all]
  have len := List.toFinset_card_of_nodup nd
  by_cases empty : vs.length = 0
  · have card : Fintype.card V = 0 := by rw [← Finset.card_univ,← univ,len,empty]
    have free (g : V → V) : G.maxCost g = 0 := Nat.eq_zero_of_le_zero (by
      simpa [card] using G.maxCost_le_card_sub_one g)
    simp [free,empty,Real.zero_rpow he.ne']
  have hn : 0 < vs.length := by omega
  have hb : 0 < B := by omega
  obtain ⟨hk,size,enough,_⟩ := rounds_spec vs.length hn
  have good := program_spec all G.pos B _ hb hk r vs.toFinset 1 ((rootA vs.length r)^2)
    (rootA vs.length r) (by simp) (by rwa [len]) (by rwa [len])
    (by rw [len,Rat.cast_one]; exact root_fits _ _ hn (by exact_mod_cast hb)) J w ok.valid eq
  have loss := signed_loss ok (program vs B (rounds vs.length) r vs.toFinset 1
      ((rootA vs.length r)^2) w) (dyadicLoss vs.length B r)
    (fun x y e => by
      have h := good.1 x (by simp [all]) y (by simp [all]) e
      rw [Rat.cast_one] at h
      exact h)
    (fun x => by
      apply le_trans _ (show ⌊(2097152 * (rounds vs.length : ℝ)^2)^r * B *
          (rootA vs.length r : ℝ)^2⌋₊ ≤ dyadicLoss vs.length B r from by
        apply Nat.floor_le_of_le
        unfold dyadicLoss; push_cast; exact le_rfl)
      simpa [SignedGraph.posErr,all] using good.2 x (by simp [all]))
  exact le_trans (by exact_mod_cast loss) (dyadic_cost _ B r hn ε he depth)

/-- On every signed graph the computed labels compete with every partition.
The only algorithmic hypothesis concerns the solver on generated rows. -/
theorem run_spec (G : SignedGraph V) (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (solver : Solver V) (complete : CompleteOn solver vs G.pos G.neg r)
    (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r) (q : V → V) :
    (G.maxCost (run solver vs G.pos G.neg r) : ℝ) ≤
      multiplier ε r * (Fintype.card V : ℝ)^ε * G.maxCost q := by
  have len : vs.length = Fintype.card V := by
    have e : vs.toFinset = Finset.univ := by ext; simp [all]
    rw [← List.toFinset_card_of_nodup nd,e,Finset.card_univ]
  have cap : G.maxCost q ≤ vs.length := by
    rw [len]
    exact (G.maxCost_le_card_sub_one q).trans (Nat.sub_le _ _)
  have yes := complete _ cap (partition_witness G all nd q _ r
    ((G.budget_iff_maxCost_le q _).mpr le_rfl))
  rcases scan_spec (accepted solver vs G.pos G.neg r) vs.length with
    ⟨_,fail⟩ | ⟨B,_,hit,pass,low⟩
  · exact Bool.noConfusion ((fail _ cap).symm.trans yes)
  have h : search solver vs G.pos G.neg r = some B := hit
  rw [run,h,← len]
  obtain ⟨A,eq,ok⟩ := (check_relaxation G all nd (solver (rows vs G.pos G.neg B r)) B r).mp pass
  exact (roundArray_spec all nd B eq ok ε he depth).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (low _ cap yes)) (by unfold multiplier; positivity))

theorem fin_spec {n : ℕ} (G : SignedGraph (Fin n)) (solver : Solver (Fin n))
    (complete : Complete solver) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let depth := ⌈4/ε⌉₊
    (G.maxCost (run solver (List.finRange n) G.pos G.neg depth) : ℝ) ≤
      multiplier ε depth * (n : ℝ)^ε * G.maxCost q := by
  intro depth
  have h := run_spec G (vs := List.finRange n) (r := depth) (by simp) (List.nodup_finRange n)
    solver (fun _ _ => complete _) ε he (Nat.le_ceil _) q
  simpa using h

#print axioms zero_spec
#print axioms roundArray_spec
#print axioms run_spec
#print axioms fin_spec
end CorrelationClustering.Astra.Exec
