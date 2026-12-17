import CorrelationClustering.AstraCutWidth

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}

def Systems (ks : List κ) (w : ℕ) (A : Mat κ) (a : κ → ℚ) : Prop :=
  During ks w ks (table ks A).1 ∧
  ∀ j, During ks w ks (table ks (A.updateCol j a)).1

def StateWidth (M i : ℕ) (S : Cut.State κ) :=
  let p := Fintype.card κ
  (∀ j, Width (Cut.centerBits p M i) (S.c j)) ∧
  (∀ j k, Width (Cut.inputBits p M i) (S.P j k))

def CutWidth (ks : List κ) (M i : ℕ) (S : Cut.State κ) (a : κ → ℚ) :=
  let p := Fintype.card κ
  let v := (direction ks S.P a).1
  Systems ks (Cut.dirBits p M i) S.P a ∧
  (∀ j, Width (Cut.dirBits p M i) (v j)) ∧
  Width (Cut.dotBits p M i) (a ⬝ᵥ v) ∧ Width (Cut.dotBits p M i+1) (Cut.factor (a ⬝ᵥ v))

/-- Follow the exact nonterminal branches of Elim.loop with the current
cut number and the remaining fuel. Both kinds of failure are included. -/
def Stages (ks : List κ) (M : ℕ) (sep : Cut.Vec κ → Option (Cut.Vec κ)) :
    ℕ → ℕ → Cut.State κ → Prop
  | 0, i, S => StateWidth M i S
  | k+1, i, S => StateWidth M i S ∧ ∀ a, sep S.c = some a → a ≠ 0 →
      CutWidth ks M i S a ∧ Stages ks M sep k (i+1) (advance ks S a)

theorem states {M i : ℕ} {S : Cut.State κ} (path : Cut.Path M i S) : StateWidth M i S :=
  ⟨path.center_width,fun j k => Width.of_cell (path.cells j k)
    (Cut.commonDen_pos _ _ _) (Cut.input_den _ _ _)⟩

theorem cuts {M i : ℕ} {S : Cut.State κ} (all : ∀ j, j ∈ xs)
    (path : Cut.Path M i S) (a : κ → ℤ) (small : ∀ j, |a j| ≤ M) :
    CutWidth xs M i S (fun j => (a j : ℚ)) := by
  dsimp only [CutWidth]
  rw [direction_eq all]
  have dot := path.dot_width a small
  exact ⟨⟨during all (Cut.commonDen_pos _ _ _) (Cut.input_den _ _ _) _ path.cells,
    fun j => during all (Cut.commonDen_pos _ _ _) (Cut.input_den _ _ _) _
      (path.column a small j)⟩,path.direction_width a small,dot,dot.scale⟩

theorem stages (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (small : ∀ l j, |A l j| ≤ M) (δ : ℚ) (is : List ι)
    (k i : ℕ) (S : Cut.State κ) (path : Cut.Path M i S) :
    Stages xs M (Cut.separate A b δ is) k i S := by
  induction k generalizing i S with
  | zero => exact states path
  | succ k ih =>
    rw [Stages]
    refine ⟨states path,?_⟩
    intro a chosen ne
    unfold Cut.separate at chosen
    obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp chosen
    rw [advance_eq all]
    exact ⟨cuts all path (A l) (small l),ih _ _ (path.next (A l) (small l) ne)⟩

variable [Fintype ι]

omit [DecidableEq κ] [Fintype κ] in
theorem gram_entry (T : Matrix ι κ ℤ) (c : ι → ℤ) (M : ℕ)
    (small : ∀ l j, |T l j| ≤ M) (bound : ∀ l, |c l| ≤ M) (j : κ) :
    |(Tᵀ *ᵥ c) j| ≤ ((Fintype.card ι * M^2 : ℕ) : ℤ) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _l : ι, (M : ℤ)^2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,sq]
      exact mul_le_mul (small l j) (bound l) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem normal_stages (all : ∀ j, j ∈ xs) (T : Matrix ι κ ℤ) (c : ι → ℤ) (M : ℕ)
    (small : ∀ l j, |T l j| ≤ M) (bound : ∀ l, |c l| ≤ M) :
    Systems xs (detBits (Fintype.card κ) (Fintype.card ι * M^2))
      ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ)) := by
  let w := Fintype.card ι * M^2
  have one : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have int (z : ℤ) (h : |z| ≤ (w : ℤ)) : Cell 1 w (z : ℚ) := by
    simpa only [Rat.den_intCast] using (Width.int h).cell
  have cap (j k) : Cell 1 w (((Tᵀ*T).map (Int.castRingHom ℚ)) j k) :=
    int _ (gram_entry T (fun l => T l k) M small (fun l => small l k) j)
  refine ⟨during all (by decide) one _ cap,fun j => during all (by decide) one _ ?_⟩
  intro u v
  by_cases e : v = j
  · subst v; rw [updateCol_self]; exact int _ (gram_entry T c M small bound u)
  · rw [updateCol_ne e]; exact cap u v

#print axioms stages
#print axioms normal_stages
end CorrelationClustering.Astra.LP.Elim

namespace CorrelationClustering.Astra.Exec
open LP Face Matrix
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Every possible choice of tight rows on every generated budget,
including failed commitments and singular recovery systems. -/
def PivotWidths (xs : List V) (r : ℕ) (rs : List (Row V)) : Prop :=
  let ks := keys xs r
  let A := dense xs r rs
  let b := right rs
  let M := height xs.length
  let m := Fintype.card (Bool × Ids rs)
  let p := Fintype.card (Vars xs r)
  let ids := [false,true].product (indices rs)
  ∀ s : Finset (Ids rs),
    let T := mask A s
    let c := rhs b s
    let sep := Cut.separate (-(paired A s)) (-(target b s)) (weakPrecision m p M) ids
    Elim.Stages ks M sep (Cut.fuel p (Cut.radiusDen m p M)) 0 (Cut.start (Vars xs r)) ∧
    Elim.Systems ks (Elim.detBits p (Fintype.card (Ids rs) * M^2))
      ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ))

theorem budget_width (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ vs.length) : PivotWidths vs r (rows vs pos neg B r) := by
  let rs := rows vs pos neg B r
  have sm : Small vs.length r rs := rows_small all nd pos neg B r hb
  have bound := dense_bound vs rs sm
  have rb (i : Ids rs) : |right rs i| ≤ height vs.length := by
    have le := (sm i.1 (List.mem_toFinset.mp i.2)).2.1
    rw [← Int.natCast_natAbs]
    exact_mod_cast le.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < vs.length+3))
  dsimp only [PivotWidths]
  intro s
  constructor
  · apply Elim.stages (keys_all vs r) _ _ _ _ _ _ _ _ _ Cut.Path.init
    intro i j
    simpa using paired_bound _ s _ bound i j
  · apply Elim.normal_stages (keys_all vs r)
    · intro l j
      simp only [mask,of_apply]
      split
      · exact bound l j
      · simp
    · intro l
      rw [rhs]
      split
      · exact rb l
      · simp

#print axioms budget_width
end CorrelationClustering.Astra.Exec
