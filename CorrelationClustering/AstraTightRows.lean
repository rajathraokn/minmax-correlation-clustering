import CorrelationClustering.AstraProject

namespace CorrelationClustering.Astra.LP.Face
open Matrix
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Test each row once. A successful test permanently fixes that row at
equality, while all original inequalities remain in the system. -/
def grow (ask : Finset ι → Bool) : List ι → Finset ι → Finset ι
  | [], s => s
  | i::is, s => grow ask is (if ask (insert i s) then insert i s else s)

theorem grow_spec (ask : Finset ι → Bool) (P : Finset ι → Prop)
    (test : ∀ s, ask s = true ↔ P s)
    (down : ∀ s t, s ⊆ t → P t → P s) (is : List ι) (s : Finset ι) (hit : P s) :
    let out := grow ask is s
    s ⊆ out ∧ P out ∧ ∀ i ∈ is, P (insert i out) → i ∈ out := by
  induction is generalizing s with
  | nil => simp [grow,hit]
  | cons i is ih =>
    let t := if ask (insert i s) then insert i s else s
    have le : s ⊆ t := by unfold t; split <;> simp
    have ok : P t := by
      unfold t
      split
      · exact (test _).mp (by assumption)
      exact hit
    obtain ⟨sub,pass,maxi⟩ := ih t ok
    refine ⟨le.trans sub,pass,?_⟩
    intro j hj feasible
    rcases List.mem_cons.mp hj with rfl|mem
    · have yes := (test _).mpr (down _ _ (Finset.insert_subset_insert _ (le.trans sub)) feasible)
      apply sub
      simp [t,yes]
    exact maxi j mem feasible

variable (A : Matrix ι κ ℤ) (b : ι → ℤ)

def value (x : κ → ℝ) (i : ι) := (A.map (Int.castRingHom ℝ) *ᵥ x) i

def Fits (s : Finset ι) (x : κ → ℝ) :=
  (∀ i, value A x i ≤ b i) ∧ ∀ i ∈ s, value A x i = b i

def Hit (s : Finset ι) := ∃ x, Fits A b s x
def Decides (ask : Finset ι → Bool) := ∀ s, ask s = true ↔ Hit A b s
def InCube := ∀ x, (∀ i, value A x i ≤ b i) → ∀ j, 0 ≤ x j ∧ x j ≤ 1

/-- Duplicate every inequality. Reverse the second copy of selected rows. -/
def sign (s : Finset ι) (i : Bool × ι) : ℤ :=
  if i.1 = true ∧ i.2 ∈ s then -1 else 1

def paired (s : Finset ι) : Matrix (Bool × ι) κ ℤ :=
  Matrix.of fun i j => sign s i * A i.2 j

def target (s : Finset ι) (i : Bool × ι) := sign s i * b i.2

theorem paired_value (s : Finset ι) (x : κ → ℝ) (i : Bool × ι) :
    value (paired A s) x i = (sign s i : ℝ) * value A x i.2 := by
  simp [value,mulVec,dotProduct,paired,Finset.mul_sum,mul_assoc]

theorem paired_iff (s : Finset ι) (x : κ → ℝ) :
    (∀ i, value (paired A s) x i ≤ target b s i) ↔ Fits A b s x := by
  simp only [paired_value,target,Int.cast_mul]
  constructor
  · intro h
    have le (i : ι) : value A x i ≤ b i := by simpa [sign] using h (false,i)
    exact ⟨le,fun i hi => le_antisymm (le i) (by simpa [sign,hi] using h (true,i))⟩
  · rintro ⟨le,eq⟩ ⟨q,i⟩
    by_cases h : q = true ∧ i ∈ s
    · simp [eq i h.2]
    simpa [sign,h] using le i

omit [Fintype κ] in
theorem paired_bound (s : Finset ι) (M : ℕ) (bound : ∀ i j, |A i j| ≤ M) :
    ∀ i j, |paired A s i j| ≤ M := by
  intro i j
  simp only [paired,of_apply,sign]
  split <;> simpa using bound i.2 j


theorem maximal (ask : Finset ι → Bool) (exactTest : Decides A b ask)
    (is : List ι) (all : ∀ i, i ∈ is) (hit : Hit A b ∅) :
    let s := grow ask is ∅
    Hit A b s ∧ ∀ x, Fits A b s x → ∀ i, value A x i = b i → i ∈ s := by
  have down : ∀ s t, s ⊆ t → Hit A b t → Hit A b s := by
    rintro s t sub ⟨x,le,eq⟩
    exact ⟨x,le,fun i hi => eq i (sub hi)⟩
  obtain ⟨_,ok,top⟩ := grow_spec ask _ exactTest down is ∅ hit
  refine ⟨ok,fun x hx i eq => top i (all i) ⟨x,hx.1,?_⟩⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|mem
  · exact eq
  exact hx.2 _ mem

end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Mask out unselected rows so the system never changes dimension. -/
def mask (A : Matrix ι κ ℤ) (s : Finset ι) : Matrix ι κ ℤ :=
  Matrix.of fun i j => if i ∈ s then A i j else 0

def rhs (b : ι → ℤ) (s : Finset ι) (i : ι) := if i ∈ s then b i else 0

omit [Fintype ι] [DecidableEq κ] in
theorem mask_value (A : Matrix ι κ ℤ) (s : Finset ι) (x : κ → ℝ) (i : ι) :
    value (mask A s) x i = if i ∈ s then value A x i else 0 := by
  by_cases h : i ∈ s <;> simp [value,mulVec,dotProduct,mask,h]

/- At the final face, a point extreme in the paired system has no
additional tight rows. Hence the selected equations have full column rank. -/
omit [DecidableEq κ] in
theorem full_rank (A : Matrix ι κ ℤ) (b : ι → ℤ) (cube : InCube A b)
    (s : Finset ι) (hit : Hit A b s)
    (maxi : ∀ x, Fits A b s x → ∀ i, value A x i = b i → i ∈ s) :
    ∀ v : κ → ℝ, (mask A s).map (Int.castRingHom ℝ) *ᵥ v = 0 → v = 0 := by
  let L (i : Bool × ι) := (LinearMap.proj i).comp ((paired A s).map (Int.castRingHom ℝ)).mulVecLin
  let S := {x : κ → ℝ | ∀ i, value (paired A s) x i ≤ target b s i}
  have closed : IsClosed S := by
    unfold S
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    simp only [value,Matrix.mulVec,dotProduct]
    fun_prop
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := (0 : κ → ℝ)) (b := 1)).of_isClosed_subset closed
    intro x hx
    have h := cube x ((paired_iff A b s x).mp hx).1
    exact ⟨fun j => (h j).1,fun j => (h j).2⟩
  obtain ⟨y,hy⟩ := hit
  obtain ⟨x,vertex⟩ := compact.extremePoints_nonempty ⟨y,(paired_iff A b s y).mpr hy⟩
  have hx := (paired_iff A b s x).mp vertex.1
  intro v hv
  apply active_kernel L (fun i => (target b s i : ℝ)) vertex v
  intro i hi
  change value (paired A s) x i = (target b s i : ℝ) at hi
  rw [paired_value,target,Int.cast_mul] at hi
  have nz : (sign s i : ℝ) ≠ 0 := by unfold sign; split <;> norm_num
  have mem := maxi x hx i.2 (mul_left_cancel₀ nz hi)
  have zero : value (mask A s) v i.2 = 0 := congrFun hv i.2
  rw [mask_value,if_pos mem] at zero
  change value (paired A s) v i = 0
  rw [paired_value,zero,mul_zero]

/-- Exact integer output, suitable for the packet encoder. This definition
specifies the determinant and adjugate computation without a time bound. -/
def normal (T : Matrix ι κ ℤ) (c : ι → ℤ) : ℕ × (κ → ℕ) :=
  let G := Tᵀ * T
  let z := G.adjugate *ᵥ (Tᵀ *ᵥ c)
  (G.det.natAbs,fun j => (z j).natAbs)

omit [DecidableEq ι] in
theorem normal_spec (T : Matrix ι κ ℤ) (c : ι → ℤ) (x : κ → ℝ)
    (sol : T.map (Int.castRingHom ℝ) *ᵥ x = (Int.castRingHom ℝ) ∘ c)
    (inj : ∀ v : κ → ℝ, T.map (Int.castRingHom ℝ) *ᵥ v = 0 → v = 0)
    (lo : ∀ j, 0 ≤ x j) :
    0 < (normal T c).1 ∧ ∀ j, ((normal T c).2 j : ℝ) = (normal T c).1 * x j := by
  let f := Int.castRingHom ℝ
  let G := Tᵀ * T
  have mapG : G.map f = (T.map f)ᵀ * T.map f := by unfold G; rw [Matrix.map_mul]; rfl
  have nz : G.det ≠ 0 := by
    intro eq
    have zero : (G.map f).det = 0 := (f.map_det G).symm.trans (by rw [eq,map_zero])
    obtain ⟨v,hv,null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
    have mem : v ∈ LinearMap.ker (G.map f).mulVecLin := null
    rw [mapG,Matrix.ker_mulVecLin_transpose_mul_self] at mem
    exact hv (inj v mem)
  have sys : G.map f *ᵥ x = f ∘ (Tᵀ *ᵥ c) := by
    rw [mapG,← Matrix.mulVec_mulVec,sol]
    funext j
    exact (f.map_mulVec Tᵀ c j).symm
  refine ⟨Int.natAbs_pos.mpr nz,fun j => ?_⟩
  have num : f ((G.adjugate *ᵥ (Tᵀ *ᵥ c)) j) = (G.det : ℝ) * x j := by
    have adj : G.adjugate.map f = (G.map f).adjugate := f.map_adjugate G
    have eqdet : (G.map f).det = (G.det : ℝ) := (f.map_det G).symm
    rw [f.map_mulVec,adj,← sys,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec,eqdet]
    rfl
  change (((G.adjugate *ᵥ (Tᵀ *ᵥ c)) j).natAbs : ℝ) = (G.det.natAbs : ℝ) * x j
  rw [Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs]
  change |f ((G.adjugate *ᵥ (Tᵀ *ᵥ c)) j)| = _
  rw [num,abs_mul,abs_of_nonneg (lo j)]

end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A weak solver sees two copies of each row. Its candidate is needed
only for the yes/no answer, never as an exact point. -/
abbrev Weak (ι κ : Type*) :=
  Matrix (Bool × ι) κ ℤ → (Bool × ι → ℤ) → ℕ → Option (κ → ℚ)

def query (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (oracle : Weak ι κ) (s : Finset ι) :=
  (oracle (-(paired A s)) (-(target b s)) M).isSome

def WeakOn (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (oracle : Weak ι κ) :=
  ∀ s : Finset ι,
    let C := -(paired A s)
    let d := -(target b s)
    let out := oracle C d M
    let m := Fintype.card (Bool × ι)
    let n := Fintype.card κ
    let good := fun z => ∀ i, -weakPrecision m n M ≤ rowSlack C d z i
    (∀ z, out = some z → good z) ∧
    ((∃ c : κ → ℚ, ∀ z : κ → ℚ, (∀ j, |z j - c j| ≤ weakRadius m n M) → good z) →
      out.isSome)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem cast_iff (C : Matrix ι κ ℤ) (d : ι → ℤ) (z : κ → ℚ) :
    (∀ i, ((-d) i : ℝ) ≤ ∑ j, ((-C) i j : ℝ) * (z j : ℝ)) ↔
    ∀ i, value C (fun j => (z j : ℝ)) i ≤ d i := by
  simp [value,mulVec,dotProduct,neg_mul,Finset.sum_neg_distrib]

omit [DecidableEq ι] in
theorem rational_iff (C : Matrix ι κ ℤ) (d : ι → ℤ) (M : ℕ)
    (bound : ∀ i j, |C i j| ≤ M) (cube : InCube C d) :
    (∃ z : κ → ℚ, ∀ i, ((-d) i : ℚ) ≤ ∑ j, ((-C) i j : ℚ) * z j) ↔
    ∃ x, ∀ i, value C x i ≤ d i := by
  have bridge (z : κ → ℚ) :
      (∀ i, ((-d) i : ℚ) ≤ ∑ j, ((-C) i j : ℚ) * z j) ↔
      ∀ i, value C (fun j => (z j : ℝ)) i ≤ d i := by
    rw [← cast_iff]
    apply forall_congr'
    intro i
    rw [← Rat.cast_le (K := ℝ)]
    simp
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,(bridge z).mp h⟩
  · intro hit
    obtain ⟨D,a,_,_,_,ok⟩ := cube_witness C d M bound hit cube
    refine ⟨fun j => a j / (D : ℚ),(bridge _).mpr ?_⟩
    simpa [value] using ok

theorem query_spec (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (bound : ∀ i j, |A i j| ≤ M) (cube : InCube A b)
    (oracle : Weak ι κ) (ok : WeakOn A b M oracle) :
    Decides A b (query A b M oracle) := by
  intro s
  have cap := paired_bound A s M bound
  have boxed : InCube (paired A s) (target b s) :=
    fun x hx => cube x ((paired_iff A b s x).mp hx).1
  obtain ⟨sound,complete⟩ := ok s
  refine (weak_decides _ _ M hM ?_ _ sound complete).trans ?_
  · intro i j
    simpa using cap i j
  rw [rational_iff _ _ M cap boxed]
  exact exists_congr (paired_iff A b s)

#print axioms query_spec
end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem normal_cap (T : Matrix ι κ ℤ) (c : ι → ℤ)
    (M : ℕ) (bound : ∀ i j, |T i j| ≤ M) :
    (normal T c).1 ≤ denBound (Fintype.card κ) (Fintype.card ι) M := by
  have cap (i j : κ) : |(Tᵀ * T) i j| ≤ ((Fintype.card ι * M^2 : ℕ) : ℤ) := by
    rw [Matrix.mul_apply]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _k : ι, (M : ℤ)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,transpose_apply,sq]
        exact mul_le_mul (bound k i) (bound k j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have h := det_le (Tᵀ * T) _ cap
  rw [← Int.natCast_natAbs] at h
  unfold normal denBound
  dsimp only
  exact_mod_cast h

def solve (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (oracle : Weak ι κ) (is : List ι) :=
  let s := grow (query A b M oracle) is ∅
  normal (mask A s) (rhs b s)

/-- One weak decision per list entry suffices to recover the original
denominator bound. The weak routine need never output an exact solution. -/
theorem solve_spec (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (bound : ∀ i j, |A i j| ≤ M) (cube : InCube A b)
    (oracle : Weak ι κ) (ok : WeakOn A b M oracle) (is : List ι) (all : ∀ i, i ∈ is)
    (hit : Hit A b ∅) :
    let out := solve A b M oracle is
    0 < out.1 ∧ out.1 ≤ denBound (Fintype.card κ) (Fintype.card ι) M ∧
    (∀ j, out.2 j ≤ out.1) ∧ ∀ i, value A (fun j => out.2 j / (out.1 : ℝ)) i ≤ b i := by
  let s := grow (query A b M oracle) is ∅
  have test := query_spec A b M hM bound cube oracle ok
  obtain ⟨hitS,maxi⟩ := maximal A b _ test is all hit
  have rank := full_rank A b cube s hitS maxi
  obtain ⟨x,feas,tight⟩ := hitS
  have sol : (mask A s).map (Int.castRingHom ℝ) *ᵥ x = (Int.castRingHom ℝ) ∘ rhs b s := by
    funext i
    change value (mask A s) x i = ((rhs b s i : ℤ) : ℝ)
    rw [mask_value]
    by_cases h : i ∈ s
    · simpa [rhs,h] using tight i h
    simp [rhs,h]
  let out := normal (mask A s) (rhs b s)
  have both : 0 < out.1 ∧ ∀ j, (out.2 j : ℝ) = out.1 * x j :=
    normal_spec _ _ _ sol rank (fun j => (cube x feas j).1)
  have eq : (fun j => out.2 j / (out.1 : ℝ)) = x := by
    funext j
    rw [both.2,mul_div_cancel_left₀ _ (by exact_mod_cast both.1.ne')]
  refine ⟨both.1,normal_cap (mask A s) (rhs b s) M ?_,?_,?_⟩
  · intro i j
    by_cases hi : i ∈ s
    · simpa [mask,hi] using bound i j
    simp [mask,hi]
  · intro j
    have le : (out.2 j : ℝ) ≤ out.1 := by
      rw [both.2]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (cube x feas j).2
    exact_mod_cast le
  · change ∀ i, value A (fun j => out.2 j / (out.1 : ℝ)) i ≤ b i
    rw [eq]
    exact feas

#print axioms normal_cap
#print axioms solve_spec
end CorrelationClustering.Astra.LP.Face
