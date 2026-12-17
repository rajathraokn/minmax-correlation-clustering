import CorrelationClustering.AstraBoxRows

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def boxCols (xs : List V) (r : ℕ) : List (Vars xs r) :=
  ((columns xs r).attach.map fun j => (⟨j.1,List.mem_toFinset.mpr j.2⟩ : Vars xs r)).dedup

theorem box_cols_all (xs : List V) (r : ℕ) (j : Vars xs r) : j ∈ boxCols xs r := by
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨⟨j.1,List.mem_toFinset.mp j.2⟩,List.mem_attach _ _,rfl⟩

#print axioms box_cols_all
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

noncomputable def boxRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => packPoint xs r (boxSolve (dense xs r rs) (right rs) (indices rs) (boxCols xs r))

theorem box_packet_eq (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    boxRoutine vs r rs = fromWeak vs r (cuts vs r) rs := by
  intro rs
  unfold boxRoutine fromWeak
  rw [box_solve_eq _ _ (height vs.length) (by unfold height; exact Nat.mul_pos (by omega) (by omega))
    (dense_bound vs rs (rows_small all nd pos neg B r hb)) (dense_cube all nd pos neg B r hb)
    (cuts vs r rs) (cuts_spec all nd pos neg r B hb) (indices rs) (boxCols vs r)
    (indices_all rs) (box_cols_all vs r) (List.nodup_dedup _)]

#print axioms box_packet_eq
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem box_trials_eq (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (r k : ℕ) (hk : k ≤ vs.length) :
    trials (boxRoutine vs r) pos neg k = trials (fromWeak vs r (cuts vs r)) pos neg k := by
  have step (b : ℕ) (hb : b ≤ vs.length) :
      trial (boxRoutine vs r) pos neg b = trial (fromWeak vs r (cuts vs r)) pos neg b := by
    simp only [trial,(generate_spec vs pos neg b r).1,box_packet_eq all nd pos neg b r hb]
  induction k with
  | zero => exact step 0 hk
  | succ k ih => rw [trials,trials,ih (by omega),step _ hk]

#print axioms box_trials_eq
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

theorem box_cluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    (checked (boxRoutine (List.finRange n) r) G.pos G.neg).1 = cluster G r := by
  unfold cluster checked
  simp only [box_trials_eq (vs := List.finRange n) (by simp) (List.nodup_finRange n) G.pos G.neg r _ le_rfl]

#print axioms box_cluster_eq
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

theorem box_approx {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (checked (boxRoutine (List.finRange n) r) G.pos G.neg).1 : ℝ) ≤
      multiplier ε r * (n : ℝ)^ε * G.maxCost q := by
  intro r
  rw [box_cluster_eq]
  exact deterministic_fin G ε he q

#print axioms box_approx
end CorrelationClustering.Astra.Exec
