import CorrelationClustering.AstraBoxKeyGraph
import CorrelationClustering.AstraBoxPick

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

def graphKey (vs : List V) (pos neg : V → Finset V) (r B : ℕ) :=
  let rs := rows vs pos neg B r
  directInput (dense vs r rs) (right rs) (indices rs) (boxCols vs r)

theorem packet_on_hit (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let A := dense vs r rs
    let b := right rs
    let out := boxSolve A b (indices rs) (boxCols vs r)
    let w := asSolver (boxRoutine vs r) rs
    Hit A b ∅ → check w rs = true ∧
      ∀ j : Vars vs r, w j.1 = (out.2 j : ℚ) / out.1 := by
  intro rs A b out w hit
  let M := height vs.length
  have sm : LP.Small vs.length r rs := rows_small all nd pos neg B r hb
  have hM : 1 ≤ M := by unfold M height; exact Nat.mul_pos (by omega) (by omega)
  have bd := dense_bound vs rs sm
  have cube := dense_cube all nd pos neg B r hb
  have ok := cuts_spec all nd pos neg r B hb
  have good := solve_spec A b M hM bd cube (cuts vs r rs) ok (indices rs) (indices_all rs) hit
  have eq : out = solve A b M (cuts vs r rs) (indices rs) :=
    box_solve_eq _ _ M hM bd cube _ ok _ _ (indices_all rs) (box_cols_all vs r) (List.nodup_dedup _)
  rw [← eq] at good
  obtain ⟨hd,cap,small,feas⟩ := good
  have le : out.1 ≤ 2^bitBound vs.length r := by
    refine (cap.trans (den_bits _ _ _)).trans ?_
    have cols := (List.toFinset_card_le _).trans (columns_bound vs r)
    have size := (List.toFinset_card_le _).trans (rows_bound vs pos neg B r)
    simp only [Vars,Ids,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul cols (Nat.add_le_add_right (Nat.add_le_add cols size) _))
  have read : ∀ j : Vars vs r, w j.1 = (out.2 j : ℚ) / out.1 :=
    packPoint_eq all out hd le small
  refine ⟨(check_iff _ _).mpr ((dense_iff all rs sm _).mpr ?_),read⟩
  have same : (fun j : Vars vs r => (w j.1 : ℝ)) = fun j => out.2 j / (out.1 : ℝ) := by
    funext j
    rw [read j]
    simp
  rw [same]
  exact feas

theorem graph_accepts (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    answer (jobFace (graphKey vs pos neg r B)) =
      accepted (asSolver (boxRoutine vs r)) vs pos neg r B := by
  obtain ⟨_,_,_,_,_,eq,_⟩ := key_graph all nd pos neg B r hb
  rw [Bool.eq_iff_iff,answer_spec]
  refine eq.trans ⟨fun hit => (packet_on_hit all nd pos neg B r hb hit).1,fun ok => ?_⟩
  have holds := (check_iff _ _).mp ok
  exact ⟨_,(dense_iff all _ (rows_small all nd pos neg B r hb) _).mp holds,by simp⟩

theorem graph_values (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let q := jobFace (graphKey vs pos neg r B)
    let ks := boxCols vs r
    let w := asSolver (boxRoutine vs r) (rows vs pos neg B r)
    Feasible q → ∀ x : Fin q.cols → ℚ,
      (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
      ∀ (i : Fin q.cols) (j : Fin ks.length), i.val = j.val → x i = w (ks.get j).1 := by
  intro q ks w hit x h i j same
  obtain ⟨_,_,_,_,_,eq,agree⟩ := key_graph all nd pos neg B r hb
  exact ((agree x h).2 i j same).trans
    ((packet_on_hit all nd pos neg B r hb (eq.mp hit)).2 (ks.get j)).symm

#print axioms packet_on_hit
#print axioms graph_accepts
#print axioms graph_values
end CorrelationClustering.Astra.UnitBox
