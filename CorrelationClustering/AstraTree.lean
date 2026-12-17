import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Conditional spanning-tree step of Astra's general-graph rounding

This module checks the root-tree part of §7 of the Astra argument: equations (4)–(5)
of the three-tenths manuscript and the diameter implication (6).

The only data are joint pair-separation numbers `S a b c d = Pr[a ≁ b ∧ c ≁ d]`.
Every field of `JointSep` mentions at most five vertices, so it follows from
consistent local partition laws of scope five; no joint law on the whole root tree
is assumed. The tree-path sum is a numerical sum of these triangle inequalities.

Main results:

* `JointSep.joint_le_walk`: equation (4), `Pr[X_e, E_ij] ≤ ∑_{f ∈ P_ij} Pr[X_e, E_f]`.
* `JointSep.cond_le_walk`, `JointSep.cond_le_tree`: equation (5) under the bottleneck
  property `p_f ≤ p_ij` on the path; edges with `p_f = 0` contribute zero.
* `JointSep.cond_far`: far pairs with near roots have conditional distance ≥ 6/7.
* `JointSep.diameter_transfer`, `BottleneckTree.diameter_transfer`: equation (6), a mixture
  distance below `1/(2K)` forces original distance below `μ/8 = 32R`.
* `JointSep.mixture_budget`: the mixture inherits every positive budget when the tree
  has at most `K - 1` edges; `mixture_triangle` and `mixture_eq_zero` record that it is a
  pseudometric with the zero atoms of `d`.
-/

namespace CorrelationClustering.Astra

/-- Joint pair-separation probabilities `S a b c d = Pr[a ≁ b ∧ c ≁ d]`.
Each field involves at most five vertices. -/
structure JointSep (V : Type*) where
  S : V → V → V → V → ℝ
  nonneg : ∀ a b c d, 0 ≤ S a b c d
  swap : ∀ a b c d, S a b c d = S c d a b
  symm : ∀ a b c d, S a b c d = S b a c d
  self_zero : ∀ a c d, S a a c d = 0
  tri : ∀ a b c x y, S a c x y ≤ S a b x y + S b c x y
  le_sep : ∀ a b c d, S a b c d ≤ S a b a b

/-- Walks along a finite set of unordered edges, recording the traversed edges. -/
inductive TreeWalk {V : Type*} (F : Finset (Sym2 V)) : V → V → List (Sym2 V) → Prop
  | nil (a : V) : TreeWalk F a a []
  | cons {a b c : V} {es : List (Sym2 V)} :
      s(a, b) ∈ F → TreeWalk F b c es → TreeWalk F a c (s(a, b) :: es)

theorem TreeWalk.mem {V : Type*} {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) : ∀ e ∈ es, e ∈ F := by
  induction hw with
  | nil => simp
  | cons hab _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hab
    · exact ih e he

namespace TreeWalk

variable {V : Type*} {F G : Finset (Sym2 V)}

theorem mono (hFG : F ⊆ G) {i j : V} {es : List (Sym2 V)} (hw : TreeWalk F i j es) :
    TreeWalk G i j es := by
  induction hw with
  | nil a => exact .nil a
  | cons hab _ ih => exact .cons (hFG hab) ih

theorem append {i j k : V} {es fs : List (Sym2 V)} (h1 : TreeWalk F i j es)
    (h2 : TreeWalk F j k fs) : TreeWalk F i k (es ++ fs) := by
  induction h1 with
  | nil a => simpa using h2
  | cons hab _ ih => exact .cons hab (ih h2)

/-- From any vertex visited by a walk, a suffix of the walk reaches its end. -/
theorem suffix {b c : V} {es : List (Sym2 V)} (hw : TreeWalk F b c es) (x : V)
    (hx : x = b ∨ ∃ e ∈ es, x ∈ e) : ∃ fs, fs <:+ es ∧ TreeWalk F x c fs := by
  induction hw with
  | nil a =>
    rcases hx with rfl | ⟨e, he, _⟩
    · exact ⟨[], List.suffix_refl _, .nil _⟩
    · simp at he
  | @cons a b c es hab hw ih =>
    rcases hx with rfl | ⟨e, he, hxe⟩
    · exact ⟨_, List.suffix_refl _, .cons hab hw⟩
    · rcases List.mem_cons.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨_, List.suffix_refl _, .cons hab hw⟩
        · exact ⟨es, List.suffix_cons _ _, hw⟩
      · obtain ⟨fs, hfs, hw'⟩ := ih (Or.inr ⟨e, he, hxe⟩)
        exact ⟨fs, hfs.trans (List.suffix_cons _ _), hw'⟩

/-- Cutting loops: every walk contains a walk with the same ends and no repeated edge. -/
theorem shorten {i j : V} {es : List (Sym2 V)} (hw : TreeWalk F i j es) :
    ∃ fs, TreeWalk F i j fs ∧ fs.Nodup ∧ ∀ e ∈ fs, e ∈ es := by
  induction hw with
  | nil a => exact ⟨[], .nil a, List.nodup_nil, by simp⟩
  | @cons a b c es hab hw ih =>
    obtain ⟨fs, hfs, hnd, hsub⟩ := ih
    by_cases ha : ∃ e ∈ fs, a ∈ e
    · obtain ⟨gs, hgs, hw'⟩ := hfs.suffix a (Or.inr ha)
      exact ⟨gs, hw', hnd.sublist hgs.sublist,
        fun e he => List.mem_cons_of_mem _ (hsub e (hgs.subset he))⟩
    · refine ⟨s(a, b) :: fs, .cons hab hfs,
        List.nodup_cons.mpr ⟨fun h => ha ⟨_, h, Sym2.mem_mk_left a b⟩, hnd⟩, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact List.mem_cons_of_mem _ (hsub e he)

end TreeWalk

namespace JointSep

variable {V : Type*} (J : JointSep V)

/-- Separation probability `d(a, b) = Pr[a ≁ b]`. -/
def sep (a b : V) : ℝ := J.S a b a b

/-- Conditional separation `Pr[u ≁ v | i ≁ j]`; it is zero when `Pr[i ≁ j] = 0`. -/
noncomputable def cond (i j u v : V) : ℝ := J.S u v i j / J.sep i j

theorem symm' (a b c d : V) : J.S a b c d = J.S a b d c := by
  rw [J.swap, J.symm, J.swap]

theorem sep_comm (a b : V) : J.sep a b = J.sep b a := by
  unfold sep
  rw [J.symm, J.symm' b a]

theorem sep_nonneg (a b : V) : 0 ≤ J.sep a b := J.nonneg a b a b

theorem sep_self (a : V) : J.sep a a = 0 := J.self_zero a a a

/-- `d` is a pseudometric. -/
theorem sep_triangle (a b c : V) : J.sep a c ≤ J.sep a b + J.sep b c := by
  unfold sep
  linarith [J.tri a b c a c, J.le_sep a b a c, J.le_sep b c a c]

theorem cond_nonneg (i j u v : V) : 0 ≤ J.cond i j u v :=
  div_nonneg (J.nonneg _ _ _ _) (J.sep_nonneg _ _)

theorem cond_comm_root (i j u v : V) : J.cond i j u v = J.cond j i u v := by
  unfold cond
  rw [J.symm' u v i j, J.sep_comm]

theorem cond_comm (i j u v : V) : J.cond i j u v = J.cond i j v u := by
  unfold cond
  rw [J.symm u v]

theorem cond_self (i j u : V) : J.cond i j u u = 0 := by
  simp [cond, J.self_zero]

/-- Each conditional distance is a pseudometric (scope five: two roots, three tests). -/
theorem cond_triangle (i j a b c : V) :
    J.cond i j a c ≤ J.cond i j a b + J.cond i j b c := by
  unfold cond
  rw [div_add_div_same]
  exact div_le_div_of_nonneg_right (J.tri a b c i j) (J.sep_nonneg i j)

/-- Conditioning preserves the zero atoms of `d`. -/
theorem cond_eq_zero (i j u v : V) (h : J.sep u v = 0) : J.cond i j u v = 0 := by
  have hle : J.S u v i j ≤ 0 := (J.le_sep u v i j).trans h.le
  simp [cond, le_antisymm hle (J.nonneg _ _ _ _)]

/-- The root roles: conditioned on `u ≁ v`, the root edge `ab` carries `Pr[a ≁ b, u ≁ v]`. -/
def edgeJoint (u v : V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => J.S a b u v, fun a b => J.symm a b u v⟩

/-- Separation probability `p_f` of a root edge. -/
def edgeSep : Sym2 V → ℝ := Sym2.lift ⟨J.sep, J.sep_comm⟩

/-- Edge-conditioned distance `d_f(u, v) = Pr[u ≁ v | f separated]`. -/
noncomputable def edgeCond (u v : V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => J.cond a b u v, fun a b => J.cond_comm_root a b u v⟩

theorem edgeCond_nonneg (u v : V) (e : Sym2 V) : 0 ≤ J.edgeCond u v e := by
  induction e using Sym2.ind with
  | h a b => simpa [edgeCond] using J.cond_nonneg a b u v

theorem edgeCond_triangle (u v w : V) (e : Sym2 V) :
    J.edgeCond u w e ≤ J.edgeCond u v e + J.edgeCond v w e := by
  induction e using Sym2.ind with
  | h a b => simpa [edgeCond] using J.cond_triangle a b u v w

/-- Equation (4): telescoping the triangle inequalities of the `X_e`-joint root distance
along any walk. This is a sum of numerical inequalities, each of scope five. -/
theorem joint_le_walk {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (u v : V) :
    J.S i j u v ≤ (es.map (J.edgeJoint u v)).sum := by
  induction hw with
  | nil a => simp [J.self_zero]
  | @cons a b c es _ _ ih =>
    simp only [List.map_cons, List.sum_cons, edgeJoint, Sym2.lift_mk]
    simp only [edgeJoint] at ih
    linarith [J.tri a b c u v]

/-- One edge of equation (5): if `p_f ≤ P` then `Pr[X_e, E_f] ≤ P d_f(e)`.
Edges with `p_f = 0` have zero joint numerator. -/
theorem edgeJoint_le (u v : V) (P : ℝ) (e : Sym2 V) (he : J.edgeSep e ≤ P) :
    J.edgeJoint u v e ≤ P * J.edgeCond u v e := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeJoint, edgeSep, edgeCond, Sym2.lift_mk] at he ⊢
    unfold cond
    rcases (J.sep_nonneg a b).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, mul_zero]
      exact (J.le_sep a b u v).trans h0.symm.le
    · rw [J.swap a b u v]
      have hx : 0 ≤ J.S u v a b / J.sep a b := div_nonneg (J.nonneg _ _ _ _) hpos.le
      calc J.S u v a b = J.sep a b * (J.S u v a b / J.sep a b) := by
              field_simp
        _ ≤ P * (J.S u v a b / J.sep a b) := mul_le_mul_of_nonneg_right he hx

theorem joint_le_mul_walk {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (u v : V) (P : ℝ) (hb : ∀ e ∈ es, J.edgeSep e ≤ P) :
    J.S i j u v ≤ P * (es.map (J.edgeCond u v)).sum :=
  calc J.S i j u v ≤ (es.map (J.edgeJoint u v)).sum := J.joint_le_walk hw u v
    _ ≤ (es.map fun e => P * J.edgeCond u v e).sum :=
        List.sum_le_sum fun e he => J.edgeJoint_le u v P e (hb e he)
    _ = P * (es.map (J.edgeCond u v)).sum := List.sum_map_mul_left _ _ _

/-- Equation (5), path form: with the bottleneck property `p_f ≤ p_ij` on the walk,
`d_ij(u, v) ≤ ∑_{f ∈ P_ij} d_f(u, v)`. -/
theorem cond_le_walk {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (hpos : 0 < J.sep i j)
    (hb : ∀ e ∈ es, J.edgeSep e ≤ J.sep i j) (u v : V) :
    J.cond i j u v ≤ (es.map (J.edgeCond u v)).sum := by
  unfold cond
  rw [div_le_iff₀ hpos, J.swap, mul_comm]
  exact J.joint_le_mul_walk hw u v _ hb

/-- A walk without repeated edges sums to at most the sum over all tree edges. -/
theorem walk_sum_le_tree {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (hnd : es.Nodup) (g : Sym2 V → ℝ) (hg : ∀ e, 0 ≤ g e) :
    (es.map g).sum ≤ ∑ e ∈ F, g e := by
  classical
  rw [← List.sum_toFinset g hnd]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he => hw.mem e (List.mem_toFinset.mp he)) (fun e _ _ => hg e)

/-- Equation (5), tree form. -/
theorem cond_le_tree {F : Finset (Sym2 V)} {i j : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (hnd : es.Nodup) (hpos : 0 < J.sep i j)
    (hb : ∀ e ∈ es, J.edgeSep e ≤ J.sep i j) (u v : V) :
    J.cond i j u v ≤ ∑ e ∈ F, J.edgeCond u v e :=
  (J.cond_le_walk hw hpos hb u v).trans
    (walk_sum_le_tree hw hnd _ (J.edgeCond_nonneg u v))

/-- Far pairs with near roots: if `d(u,i), d(v,j) ≤ 2R` and `d(u,v) ≥ 32R = μ/8`,
then `p_ij ≥ 28R` and `d_ij(u, v) ≥ 6/7`. -/
theorem cond_far {i j u v : V} {R : ℝ} (hR : 0 < R) (hu : J.sep u i ≤ 2 * R)
    (hv : J.sep v j ≤ 2 * R) (hfar : 32 * R ≤ J.sep u v) :
    28 * R ≤ J.sep i j ∧ 6 / 7 ≤ J.cond i j u v := by
  have huv := J.sep_triangle u i v
  have hiv := J.sep_triangle i j v
  have hjv := J.sep_comm j v
  have hp : 28 * R ≤ J.sep i j := by linarith
  have hpos : 0 < J.sep i j := by linarith
  refine ⟨hp, ?_⟩
  unfold cond
  rw [le_div_iff₀ hpos]
  -- `1 = d_ij(i,j) ≤ d_ij(i,u) + d_ij(u,v) + d_ij(v,j)`, multiplied by `p_ij`.
  have t1 := J.tri i u j i j
  have t2 := J.tri u v j i j
  have e1 : J.S i u i j = J.S u i i j := J.symm i u i j
  have b1 := J.le_sep u i i j
  have b2 := J.le_sep v j i j
  unfold sep at hu hv hp ⊢
  linarith

/-- The tree mixture `d' = (d + ∑_{f ∈ T} d_f) / K`. -/
noncomputable def mixture (F : Finset (Sym2 V)) (K : ℝ) (u v : V) : ℝ :=
  (J.sep u v + ∑ e ∈ F, J.edgeCond u v e) / K

theorem mixture_nonneg (F : Finset (Sym2 V)) {K : ℝ} (hK : 0 ≤ K) (u v : V) :
    0 ≤ J.mixture F K u v :=
  div_nonneg (add_nonneg (J.sep_nonneg u v)
    (Finset.sum_nonneg fun e _ => J.edgeCond_nonneg u v e)) hK

theorem mixture_triangle (F : Finset (Sym2 V)) {K : ℝ} (hK : 0 ≤ K) (u v w : V) :
    J.mixture F K u w ≤ J.mixture F K u v + J.mixture F K v w := by
  unfold mixture
  rw [div_add_div_same]
  apply div_le_div_of_nonneg_right _ hK
  have h1 := J.sep_triangle u v w
  have h2 : ∑ e ∈ F, J.edgeCond u w e ≤
      ∑ e ∈ F, (J.edgeCond u v e + J.edgeCond v w e) :=
    Finset.sum_le_sum fun e _ => J.edgeCond_triangle u v w e
  rw [Finset.sum_add_distrib] at h2
  linarith

theorem mixture_comm (F : Finset (Sym2 V)) (K : ℝ) (u v : V) :
    J.mixture F K u v = J.mixture F K v u := by
  unfold mixture
  congr 2
  · exact J.sep_comm u v
  · refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => simpa [edgeCond] using J.cond_comm a b u v

/-- The mixture has exactly the zero atoms of `d` (for `K > 0`). -/
theorem mixture_eq_zero (F : Finset (Sym2 V)) (K : ℝ) {u v : V} (h : J.sep u v = 0) :
    J.mixture F K u v = 0 := by
  unfold mixture
  have : ∀ e ∈ F, J.edgeCond u v e = 0 := by
    intro e _
    induction e using Sym2.ind with
    | h a b => simpa [edgeCond] using J.cond_eq_zero a b u v h
  rw [h, Finset.sum_eq_zero this]
  simp

/-- Inherited positive budget: if `d` and every tree-edge-conditioned distance has
budget `B` at `x`, and the tree has at most `K - 1` edges, then so does the mixture. -/
theorem mixture_budget (F : Finset (Sym2 V)) {K B : ℝ} (hK : (F.card : ℝ) + 1 ≤ K)
    (hB : 0 ≤ B) (x : V) (N : Finset V) (h0 : ∑ w ∈ N, J.sep x w ≤ B)
    (hF : ∀ e ∈ F, ∑ w ∈ N, J.edgeCond x w e ≤ B) :
    ∑ w ∈ N, J.mixture F K x w ≤ B := by
  have hKpos : 0 < K := by
    have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith
  unfold mixture
  rw [← Finset.sum_div, div_le_iff₀ hKpos, Finset.sum_add_distrib, Finset.sum_comm]
  have hsum : ∑ e ∈ F, ∑ w ∈ N, J.edgeCond x w e ≤ ∑ _e ∈ F, B := Finset.sum_le_sum hF
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

/-- Equation (6): if `u, v` lie within `2R` of roots `i, j` that are joined by a
bottleneck tree path, then mixture distance below `1/(2K)` forces `d(u, v) < 32R`. -/
theorem diameter_transfer {F : Finset (Sym2 V)} {i j u v : V} {es : List (Sym2 V)}
    (hw : TreeWalk F i j es) (hnd : es.Nodup) (hb : ∀ e ∈ es, J.edgeSep e ≤ J.sep i j)
    {R K : ℝ} (hR : 0 < R) (hK : 0 < K) (hu : J.sep u i ≤ 2 * R) (hv : J.sep v j ≤ 2 * R)
    (hsmall : J.mixture F K u v < 1 / (2 * K)) : J.sep u v < 32 * R := by
  by_contra hfar
  push_neg at hfar
  obtain ⟨hp, hc⟩ := J.cond_far hR hu hv hfar
  have hpos : 0 < J.sep i j := by linarith
  have htree := J.cond_le_tree hw hnd hpos hb u v
  have hA : 6 / 7 ≤ J.sep u v + ∑ e ∈ F, J.edgeCond u v e := by
    linarith [J.sep_nonneg u v]
  unfold mixture at hsmall
  rw [div_lt_div_iff₀ hK (by positivity)] at hsmall
  nlinarith

end JointSep

/-- A spanning structure on the roots `Q`: at most `|Q| - 1` edges, and every pair of
roots is joined by a path without repeated edges whose edges satisfy `p_f ≤ p_ij`.
A minimum spanning tree has these properties. -/
structure BottleneckTree {V : Type*} (J : JointSep V) (Q : Finset V) where
  edges : Finset (Sym2 V)
  card_le : edges.card + 1 ≤ Q.card
  path : ∀ i ∈ Q, ∀ j ∈ Q, ∃ es : List (Sym2 V),
    TreeWalk edges i j es ∧ es.Nodup ∧ ∀ e ∈ es, J.edgeSep e ≤ J.sep i j

namespace BottleneckTree

variable {V : Type*} {J : JointSep V} {Q : Finset V}

/-- Equation (6) for the heavy residual: with every vertex within `2R` of its root, a
cluster of mixture diameter below `D'/2 = 1/(2K)`, `K = |Q|`, has original diameter
below `μ/8 = 32R`. -/
theorem diameter_transfer (T : BottleneckTree J Q) (root : V → V)
    (hroot : ∀ x, root x ∈ Q) {R : ℝ} (hR : 0 < R) {u v : V}
    (hu : J.sep u (root u) ≤ 2 * R) (hv : J.sep v (root v) ≤ 2 * R)
    (hsmall : J.mixture T.edges Q.card u v < 1 / (2 * Q.card)) :
    J.sep u v < 32 * R := by
  obtain ⟨es, hw, hnd, hb⟩ := T.path _ (hroot u) _ (hroot v)
  have hK : (0 : ℝ) < Q.card := by
    have := T.card_le
    exact_mod_cast (show 0 < Q.card by omega)
  exact J.diameter_transfer hw hnd hb hR hK hu hv hsmall

/-- The mixture used for the heavy residual inherits budget `B`. -/
theorem mixture_budget (T : BottleneckTree J Q) {B : ℝ} (hB : 0 ≤ B) (x : V)
    (N : Finset V) (h0 : ∑ w ∈ N, J.sep x w ≤ B)
    (hF : ∀ e ∈ T.edges, ∑ w ∈ N, J.edgeCond x w e ≤ B) :
    ∑ w ∈ N, J.mixture T.edges Q.card x w ≤ B :=
  J.mixture_budget T.edges (by exact_mod_cast T.card_le) hB x N h0 hF

end BottleneckTree

/-! ## Existence of a bottleneck tree: Kruskal's scan with union-find labels -/

section Kruskal

variable {V : Type*} [DecidableEq V]

/-- Union-find merge: the class of `b` joins the class of `a`. -/
def mergeRep (rep : V → V) (a b : V) : V → V :=
  fun x => if rep x = rep b then rep a else rep x

/-- Kruskal's scan over a list of root pairs: add a pair exactly when its ends carry
different class labels. -/
def kruskal : List (V × V) → Finset (Sym2 V) → (V → V) → Finset (Sym2 V) × (V → V)
  | [], F, rep => (F, rep)
  | q :: ps, F, rep =>
    if rep q.1 = rep q.2 then kruskal ps F rep
    else kruskal ps (insert s(q.1, q.2) F) (mergeRep rep q.1 q.2)

/-- Union-find invariant on the roots `Q`: equal labels are joined by a walk, every
edge joins equal labels, and edges plus classes count the roots. -/
structure KruskalInv (Q : Finset V) (F : Finset (Sym2 V)) (rep : V → V) : Prop where
  walk : ∀ x ∈ Q, ∀ y ∈ Q, rep x = rep y → ∃ es, TreeWalk F x y es
  edge : ∀ x y, s(x, y) ∈ F → rep x = rep y
  card : F.card + (Q.image rep).card = Q.card

theorem kruskalInv_init (Q : Finset V) : KruskalInv Q ∅ id where
  walk x _ y _ h := ⟨[], by subst h; exact .nil _⟩
  edge x y h := by simp at h
  card := by simp

theorem KruskalInv.merge {Q : Finset V} {F : Finset (Sym2 V)} {rep : V → V}
    (inv : KruskalInv Q F rep) {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (hne : rep a ≠ rep b) :
    KruskalInv Q (insert s(a, b) F) (mergeRep rep a b) where
  walk x hx y hy h := by
    have lift : ∀ {x y}, x ∈ Q → y ∈ Q → rep x = rep y →
        ∃ es, TreeWalk (insert s(a, b) F) x y es := fun hx hy h =>
      (inv.walk _ hx _ hy h).imp fun _ hw => hw.mono (Finset.subset_insert _ _)
    have hab : TreeWalk (insert s(a, b) F) a b [s(a, b)] :=
      .cons (Finset.mem_insert_self _ _) (.nil b)
    have hba : TreeWalk (insert s(a, b) F) b a [s(b, a)] :=
      .cons (by simp [Sym2.eq_swap]) (.nil a)
    unfold mergeRep at h
    by_cases hxb : rep x = rep b <;> by_cases hyb : rep y = rep b
    · exact lift hx hy (hxb.trans hyb.symm)
    · rw [if_pos hxb, if_neg hyb] at h
      obtain ⟨e1, w1⟩ := lift hx hb hxb
      obtain ⟨e2, w2⟩ := lift ha hy h
      exact ⟨_, (w1.append hba).append w2⟩
    · rw [if_neg hxb, if_pos hyb] at h
      obtain ⟨e1, w1⟩ := lift hx ha h
      obtain ⟨e2, w2⟩ := lift hb hy hyb.symm
      exact ⟨_, (w1.append hab).append w2⟩
    · rw [if_neg hxb, if_neg hyb] at h
      exact lift hx hy h
  edge x y hxy := by
    rcases Finset.mem_insert.mp hxy with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mergeRep]
    · simp only [mergeRep, inv.edge x y h]
  card := by
    have hnot : s(a, b) ∉ F := fun h => hne (inv.edge a b h)
    have himg : Q.image (mergeRep rep a b) = (Q.image rep).erase (rep b) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, mergeRep]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxb : rep x = rep b
        · rw [if_pos hxb]; exact ⟨hne, a, ha, rfl⟩
        · rw [if_neg hxb]; exact ⟨hxb, x, hx, rfl⟩
      · rintro ⟨hz, x, hx, rfl⟩
        exact ⟨x, hx, if_neg hz⟩
    have hmem : rep b ∈ Q.image rep := Finset.mem_image_of_mem rep hb
    have hpos : 0 < (Q.image rep).card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [Finset.card_insert_of_notMem hnot, himg, Finset.card_erase_of_mem hmem]
    have := inv.card
    omega

theorem kruskal_spec (J : JointSep V) (Q : Finset V) :
    ∀ (ps : List (V × V)) (F : Finset (Sym2 V)) (rep : V → V),
      (∀ q ∈ ps, q.1 ∈ Q ∧ q.2 ∈ Q) →
      ps.Pairwise (fun x y => J.sep x.1 x.2 ≤ J.sep y.1 y.2) →
      KruskalInv Q F rep →
      (∀ e ∈ F, ∀ q ∈ ps, J.edgeSep e ≤ J.sep q.1 q.2) →
      KruskalInv Q (kruskal ps F rep).1 (kruskal ps F rep).2 ∧ F ⊆ (kruskal ps F rep).1 ∧
        ∀ q ∈ ps, ∃ es, TreeWalk (kruskal ps F rep).1 q.1 q.2 es ∧
          ∀ e ∈ es, J.edgeSep e ≤ J.sep q.1 q.2
  | [], F, rep, _, _, inv, _ => ⟨inv, subset_rfl, by simp⟩
  | ⟨a, b⟩ :: ps, F, rep, hmem, hsort, inv, hW => by
    have ha := (hmem _ (List.mem_cons_self ..)).1
    have hb := (hmem _ (List.mem_cons_self ..)).2
    have hmem' : ∀ q ∈ ps, q.1 ∈ Q ∧ q.2 ∈ Q := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
    have hsort' := hsort.of_cons
    simp only [kruskal]
    split_ifs with h
    · obtain ⟨inv', sub, walks⟩ := kruskal_spec J Q ps F rep hmem' hsort' inv
        (fun e he q hq => hW e he q (List.mem_cons_of_mem _ hq))
      refine ⟨inv', sub, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨es, hw⟩ := inv.walk a ha b hb h
        exact ⟨es, hw.mono sub, fun e he => hW e (hw.mem e he) _ (List.mem_cons_self ..)⟩
      · exact walks q hq
    · have inv1 := inv.merge ha hb h
      have hW1 : ∀ e ∈ insert s(a, b) F, ∀ q ∈ ps, J.edgeSep e ≤ J.sep q.1 q.2 := by
        intro e he q hq
        rcases Finset.mem_insert.mp he with rfl | he
        · simpa [JointSep.edgeSep] using List.rel_of_pairwise_cons hsort hq
        · exact hW e he q (List.mem_cons_of_mem _ hq)
      obtain ⟨inv', sub, walks⟩ := kruskal_spec J Q ps _ _ hmem' hsort' inv1 hW1
      refine ⟨inv', (Finset.subset_insert _ _).trans sub, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨[s(a, b)], TreeWalk.cons (sub (Finset.mem_insert_self _ _)) (.nil b), ?_⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        simp [JointSep.edgeSep]
      · exact walks q hq

/-- All root pairs, sorted by separation probability. -/
noncomputable def rootPairs (J : JointSep V) (Q : Finset V) : List (V × V) :=
  (Q ×ˢ Q).toList.mergeSort (fun x y => decide (J.sep x.1 x.2 ≤ J.sep y.1 y.2))

omit [DecidableEq V] in
theorem mem_rootPairs (J : JointSep V) (Q : Finset V) (q : V × V) :
    q ∈ rootPairs J Q ↔ q.1 ∈ Q ∧ q.2 ∈ Q := by
  unfold rootPairs
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_product]

omit [DecidableEq V] in
theorem rootPairs_sorted (J : JointSep V) (Q : Finset V) :
    (rootPairs J Q).Pairwise (fun x y => J.sep x.1 x.2 ≤ J.sep y.1 y.2) := by
  unfold rootPairs
  refine (List.sorted_mergeSort ?_ ?_ _).imp ?_
  · intro x y z hxy hyz
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  · intro x y
    simpa using le_total _ _
  · intro x y h
    simpa using h

/-- Kruskal's tree on the roots: at most `|Q| - 1` edges, and every pair of roots is
joined by a repeat-free path whose edges satisfy the bottleneck property. -/
noncomputable def kruskalTree (J : JointSep V) (Q : Finset V) (hQ : Q.Nonempty) :
    BottleneckTree J Q :=
  have spec := kruskal_spec J Q (rootPairs J Q) ∅ id
    (fun q hq => (mem_rootPairs J Q q).mp hq) (rootPairs_sorted J Q)
    (kruskalInv_init Q) (by simp)
  { edges := (kruskal (rootPairs J Q) ∅ id).1
    card_le := by
      have hcard := spec.1.card
      have hpos : 0 < (Q.image (kruskal (rootPairs J Q) ∅ id).2).card :=
        Finset.card_pos.mpr (hQ.image _)
      omega
    path := by
      intro i hi j hj
      obtain ⟨es, hw, hb⟩ := spec.2.2 (i, j) ((mem_rootPairs J Q _).mpr ⟨hi, hj⟩)
      obtain ⟨fs, hfs, hnd, hsub⟩ := hw.shorten
      exact ⟨fs, hfs, hnd, fun e he => hb e (hsub e he)⟩ }

end Kruskal

/-! ## Unconditional form of equation (6) -/

/-- For any joint-separation data and nonempty root set `Q` covering every vertex within
`2R`, the Kruskal-tree mixture with `K = |Q|` satisfies the diameter transfer. -/
theorem kruskal_diameter_transfer {V : Type*} [DecidableEq V] (J : JointSep V)
    (Q : Finset V) (hQ : Q.Nonempty) (root : V → V) (hroot : ∀ x, root x ∈ Q)
    {R : ℝ} (hR : 0 < R) {u v : V} (hu : J.sep u (root u) ≤ 2 * R)
    (hv : J.sep v (root v) ≤ 2 * R)
    (hsmall : J.mixture (kruskalTree J Q hQ).edges Q.card u v < 1 / (2 * Q.card)) :
    J.sep u v < 32 * R :=
  (kruskalTree J Q hQ).diameter_transfer root hroot hR hu hv hsmall

/-! ## Scope-five local laws give joint-separation data -/

/-- A local partition law: finitely many weighted labelings (weights need not sum to one). -/
abbrev LocalLaw (V : Type*) := List (ℝ × (V → ℕ))

/-- `Pr[a ≁ b ∧ c ≁ d]` under a local law. -/
def LocalLaw.twoSep {V : Type*} (L : LocalLaw V) (a b c d : V) : ℝ :=
  (L.map fun q => if q.2 a ≠ q.2 b ∧ q.2 c ≠ q.2 d then q.1 else 0).sum

/-- Local laws on vertex sets of size at most five, with nonnegative weights, whose
two-pair separation probabilities agree on any two sets containing the four vertices.
Marginal consistency of the local LP implies this. -/
structure ScopeFiveLaws (V : Type*) [DecidableEq V] where
  law : Finset V → LocalLaw V
  nonneg : ∀ s, ∀ q ∈ law s, 0 ≤ q.1
  consistent : ∀ (s t : Finset V) (a b c d : V), {a, b, c, d} ⊆ s → {a, b, c, d} ⊆ t →
    s.card ≤ 5 → t.card ≤ 5 → (law s).twoSep a b c d = (law t).twoSep a b c d

namespace ScopeFiveLaws

variable {V : Type*} [DecidableEq V] (L : ScopeFiveLaws V)

/-- The joint separation probability read from the law on `{a, b, c, d}`. -/
def S (a b c d : V) : ℝ := (L.law {a, b, c, d}).twoSep a b c d

theorem S_eq (s : Finset V) {a b c d : V} (hs : {a, b, c, d} ⊆ s) (hc : s.card ≤ 5) :
    L.S a b c d = (L.law s).twoSep a b c d :=
  L.consistent _ _ a b c d subset_rfl hs (Finset.card_le_four.trans (by norm_num)) hc

omit [DecidableEq V] in
theorem sum_ite_le (W : LocalLaw V) (hW : ∀ q ∈ W, 0 ≤ q.1) (P A B : (V → ℕ) → Prop)
    [DecidablePred P] [DecidablePred A] [DecidablePred B] (h : ∀ f, P f → A f ∨ B f) :
    (W.map fun q => if P q.2 then q.1 else 0).sum ≤
      (W.map fun q => if A q.2 then q.1 else 0).sum +
        (W.map fun q => if B q.2 then q.1 else 0).sum := by
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun q hq => ?_
  have hq0 := hW q hq
  by_cases hp : P q.2
  · rcases h q.2 hp with ha | hb
    · by_cases hb : B q.2 <;> simp [hp, ha, hb, hq0]
    · by_cases ha : A q.2 <;> simp [hp, ha, hb, hq0]
  · by_cases ha : A q.2 <;> by_cases hb : B q.2 <;> simp [hp, ha, hb, hq0]

omit [DecidableEq V] in
theorem twoSep_nonneg (W : LocalLaw V) (hW : ∀ q ∈ W, 0 ≤ q.1) (a b c d : V) :
    0 ≤ W.twoSep a b c d := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact hW q hq
  · exact le_rfl

theorem sub4 {a b c d x y z w : V} (h : ∀ t, t = x ∨ t = y ∨ t = z ∨ t = w →
    t = a ∨ t = b ∨ t = c ∨ t = d) : ({x, y, z, w} : Finset V) ⊆ {a, b, c, d} := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  exact h t ht

/-- Scope-five local laws determine joint-separation data satisfying every field of
`JointSep`; the triangle field is read from the law on five vertices. -/
def toJointSep : JointSep V where
  S := L.S
  nonneg a b c d := twoSep_nonneg _ (L.nonneg _) a b c d
  swap a b c d := by
    rw [L.S_eq {a, b, c, d} (a := c) (b := d) (c := a) (d := b)
      (sub4 fun t ht => by tauto) (Finset.card_le_four.trans (by norm_num))]
    unfold S LocalLaw.twoSep
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [and_comm]
  symm a b c d := by
    rw [L.S_eq {a, b, c, d} (a := b) (b := a) (c := c) (d := d)
      (sub4 fun t ht => by tauto) (Finset.card_le_four.trans (by norm_num))]
    unfold S LocalLaw.twoSep
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [ne_comm]
  self_zero a c d := by
    simp [S, LocalLaw.twoSep]
  tri a b c x y := by
    have h5 : ({a, b, c, x, y} : Finset V).card ≤ 5 := Finset.card_le_five
    have s1 : ({a, c, x, y} : Finset V) ⊆ {a, b, c, x, y} := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
    have s2 : ({a, b, x, y} : Finset V) ⊆ {a, b, c, x, y} := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
    have s3 : ({b, c, x, y} : Finset V) ⊆ {a, b, c, x, y} := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
    rw [L.S_eq _ s1 h5, L.S_eq _ s2 h5, L.S_eq _ s3 h5]
    unfold LocalLaw.twoSep
    exact sum_ite_le _ (L.nonneg _) (fun f => f a ≠ f c ∧ f x ≠ f y)
      (fun f => f a ≠ f b ∧ f x ≠ f y) (fun f => f b ≠ f c ∧ f x ≠ f y)
      (fun f hf => by
        by_cases hab : f a = f b
        · exact Or.inr ⟨hab ▸ hf.1, hf.2⟩
        · exact Or.inl ⟨hab, hf.2⟩)
  le_sep a b c d := by
    have h4 : ({a, b, c, d} : Finset V).card ≤ 5 := Finset.card_le_four.trans (by norm_num)
    rw [L.S_eq {a, b, c, d} (a := a) (b := b) (c := a) (d := b)
      (sub4 fun t ht => by tauto) h4]
    unfold S LocalLaw.twoSep
    have := sum_ite_le _ (L.nonneg {a, b, c, d}) (fun f => f a ≠ f b ∧ f c ≠ f d)
      (fun f => f a ≠ f b ∧ f a ≠ f b) (fun _ => False) (fun f hf => Or.inl ⟨hf.1, hf.1⟩)
    simpa using this

end ScopeFiveLaws

/-! ## End-to-end form from scope-five local laws -/

/-- From scope-five local laws: with roots `Q` covering every vertex within `2R`, the
mixture over Kruskal's root tree, `K = |Q|`, maps mixture distance below `1/(2K)` to
original distance below `μ/8 = 32R`. -/
theorem scopeFive_diameter_transfer {V : Type*} [DecidableEq V] (L : ScopeFiveLaws V)
    (Q : Finset V) (hQ : Q.Nonempty) (root : V → V) (hroot : ∀ x, root x ∈ Q)
    {R : ℝ} (hR : 0 < R) {u v : V} (hu : L.toJointSep.sep u (root u) ≤ 2 * R)
    (hv : L.toJointSep.sep v (root v) ≤ 2 * R)
    (hsmall : L.toJointSep.mixture (kruskalTree L.toJointSep Q hQ).edges Q.card u v <
      1 / (2 * Q.card)) :
    L.toJointSep.sep u v < 32 * R :=
  kruskal_diameter_transfer L.toJointSep Q hQ root hroot hR hu hv hsmall

/-- From scope-five local laws: the Kruskal-tree mixture inherits the unconditional and
tree-edge-conditioned positive budgets at every vertex. -/
theorem scopeFive_mixture_budget {V : Type*} [DecidableEq V] (L : ScopeFiveLaws V)
    (Q : Finset V) (hQ : Q.Nonempty) {B : ℝ} (hB : 0 ≤ B) (x : V) (N : Finset V)
    (h0 : ∑ w ∈ N, L.toJointSep.sep x w ≤ B)
    (hF : ∀ e ∈ (kruskalTree L.toJointSep Q hQ).edges,
      ∑ w ∈ N, L.toJointSep.edgeCond x w e ≤ B) :
    ∑ w ∈ N, L.toJointSep.mixture (kruskalTree L.toJointSep Q hQ).edges Q.card x w ≤ B :=
  (kruskalTree L.toJointSep Q hQ).mixture_budget hB x N h0 hF

end CorrelationClustering.Astra

#print axioms CorrelationClustering.Astra.JointSep.joint_le_walk
#print axioms CorrelationClustering.Astra.JointSep.cond_le_tree
#print axioms CorrelationClustering.Astra.JointSep.cond_far
#print axioms CorrelationClustering.Astra.JointSep.mixture_budget
#print axioms CorrelationClustering.Astra.JointSep.mixture_triangle
#print axioms CorrelationClustering.Astra.BottleneckTree.diameter_transfer
#print axioms CorrelationClustering.Astra.BottleneckTree.mixture_budget
#print axioms CorrelationClustering.Astra.TreeWalk.shorten
#print axioms CorrelationClustering.Astra.KruskalInv.merge
#print axioms CorrelationClustering.Astra.kruskal_spec
#print axioms CorrelationClustering.Astra.kruskalTree
#print axioms CorrelationClustering.Astra.kruskal_diameter_transfer
#print axioms CorrelationClustering.Astra.ScopeFiveLaws.toJointSep
#print axioms CorrelationClustering.Astra.scopeFive_diameter_transfer
#print axioms CorrelationClustering.Astra.scopeFive_mixture_budget
