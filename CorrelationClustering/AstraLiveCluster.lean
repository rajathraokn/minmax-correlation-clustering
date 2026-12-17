import CorrelationClustering.AstraLivePacket

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def liveRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => (livePacket xs r rs).1

def liveCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (liveRoutine (List.finRange n) r) G.pos G.neg).1

theorem liveCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    liveCluster G r = cluster G r := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  rw [← scalarCluster_eq,liveCluster,scalarCluster,checked_congr _ (scalarRoutine _ r) _ _
    (fun B hb => (livePacket_spec _ all _ _ (dimensions _ G.pos G.neg r B)
      (rows_small all (List.nodup_finRange n) G.pos G.neg B r hb)
      (budget_width all (List.nodup_finRange n) G.pos G.neg r B hb)).1)]

def liveWork (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∑ B ∈ Finset.range (xs.length+1), (livePacket xs r (rows xs pos neg B r)).2

theorem live_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    liveWork vs pos neg r ≤ (vs.length+524288)^(4440*r+22202) := by
  have per (B : ℕ) (h : B ∈ Finset.range (vs.length+1)) :
      (livePacket vs r (rows vs pos neg B r)).2 ≤
        (scalarPacket vs r (rows vs pos neg B r)).2 + (vs.length+524288)^(4440*r+22200) := by
    have hb := Nat.le_of_lt_succ (Finset.mem_range.mp h)
    have le := (livePacket_spec _ all _ _ (dimensions vs pos neg r B)
      (rows_small all nd pos neg B r hb) (budget_width all nd pos neg r B hb)).2
    rw [← pow_mul,show (24*r+120)*185 = 4440*r+22200 by ring] at le
    exact le
  refine le_trans (Finset.sum_le_sum per) ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have z := le_refl ((vs.length+524288)^(4440*r+22200))
  have charge := Rate.times (Rate.small (show vs.length+1 ≤ vs.length+524288 by omega)) z
  exact (Rate.plus (by omega : 2 ≤ vs.length+524288) (scalar_all all nd pos neg r) charge).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem remove_offset {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) (a b : ℕ) :
    (n+524288)^(a*⌈4/ε⌉₊+b) ≤ n^(20*(4*a+b)*⌈1/ε⌉₊) := by
  have one : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have cut : ⌈4/ε⌉₊ ≤ 4*⌈1/ε⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [show 4/ε = 4*(1/ε) by ring]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have base : n+524288 ≤ n^20 := by
    have large : 524288 ≤ n^19 := (show 524288 = 2^19 by decide) ▸ Nat.pow_le_pow_left hn 19
    have mid : n ≤ n^19 := (Rate.small (le_refl n)).trans (Nat.pow_le_pow_right (by omega) (by decide))
    rw [show 20 = 19+1 by decide,pow_succ]
    exact (show n+524288 ≤ n^19*2 by omega).trans (Nat.mul_le_mul_left _ hn)
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  calc
    _ ≤ 20 * (a*(4*⌈1/ε⌉₊)+b*⌈1/ε⌉₊) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ cut) (Nat.le_mul_of_pos_right _ one))
    _ = _ := by ring

/-- The modeled charges now include generating the LP parameters and
round widths and decoding fractions. Data access and rounding remain separate. -/
theorem live_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (liveCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → liveWork (List.finRange n) G.pos G.neg r ≤ n^(799240*⌈1/ε⌉₊)) := by
  intro r
  constructor
  · rw [liveCluster_eq]; exact deterministic_fin G ε he q
  intro hn
  have h := live_all (by simp : ∀ j : Fin n, j ∈ List.finRange n)
    (List.nodup_finRange n) G.pos G.neg r
  rw [List.length_finRange] at h
  exact h.trans (remove_offset hn ε he 4440 22202)

#print axioms liveCluster_eq
#print axioms live_all
#print axioms remove_offset
#print axioms live_fin
end CorrelationClustering.Astra.Exec
