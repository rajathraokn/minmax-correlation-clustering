import CorrelationClustering.AstraBoxTrace
import CorrelationClustering.AstraBoxPolicy

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

def positions : List ι → ι → List ℕ
  | [], _ => []
  | i::is, j =>
    let tail := (positions is j).map Nat.succ
    if i = j then 0::tail else tail

def chosen : List ι → List Bool → Finset ι
  | [], _ => ∅
  | _::_, [] => ∅
  | i::is, b::bs => if b then insert i (chosen is bs) else chosen is bs

theorem positions_active (is : List ι) (bits : List Bool) (j : ι) :
    active (positions is j) bits = true ↔ j ∈ chosen is bits := by
  induction is generalizing bits with
  | nil => simp [positions,chosen,active]
  | cons i is ih =>
    cases bits with
    | nil => simp [active,chosen]
    | cons b bs =>
      have tail : active ((positions is j).map Nat.succ) (b::bs) =
          active (positions is j) bs := by
        simp only [active,List.any_map,Function.comp_def,List.drop_succ_cons]
      by_cases h : i = j
      · subst i
        rw [positions,if_pos rfl]
        change (b || active ((positions is j).map Nat.succ) (b::bs)) = true ↔ _
        rw [tail]
        cases b <;> simp [chosen,ih]
      · rw [positions,if_neg h,tail,ih]
        cases b <;> simp [chosen,Ne.symm h]

#print axioms positions_active
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem chosen_step (pre rest : List ι) (i : ι) (bs : List Bool) (b : Bool)
    (len : bs.length = pre.length) :
    chosen (pre ++ i::rest) (bs ++ [b]) =
      if b then insert i (chosen (pre ++ i::rest) bs) else chosen (pre ++ i::rest) bs := by
  induction pre generalizing bs with
  | nil =>
    have e : bs = [] := List.eq_nil_of_length_eq_zero len
    subst bs
    cases b <;> cases rest <;> simp [chosen]
  | cons j pre ih =>
    cases bs with
    | nil => simp at len
    | cons c bs =>
      have e := ih bs (Nat.succ.inj len)
      cases b <;> cases c <;> simp [chosen,e,Finset.insert_comm]

#print axioms chosen_step
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

/-- The first copy of each row is fixed. The second uses every
occurrence of its index, including repeated tests. -/
def policy (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ) : Policy :=
  let ids := [false,true].product is
  ⟨⟨ids.length,ks.length,Matrix.of fun i j => A (ids.get i).2 (ks.get j),
    fun i => b (ids.get i).2⟩,
    fun i => if (ids.get i).1 then positions is (ids.get i).2 else []⟩

theorem policy_signed (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ)
    (h : List Bool) :
    propose (policy A b is ks) h = boxRows A b is ks (chosen is (true::h).reverse) := by
  have e (i : Bool × ι) :
      factor (if i.1 then positions is i.2 else []) (true::h).reverse =
        LP.Face.sign (chosen is (true::h).reverse) i := by
    rcases i with ⟨c,i⟩
    cases c
    · simp [factor,active,LP.Face.sign]
    · simp [factor,positions_active,LP.Face.sign]
  simp only [propose,policy,boxRows,paired,target,Matrix.of_apply,e]

#print axioms policy_signed
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem policy_suffix (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ)
    (todo pre : List ι) (h : List Bool) (split : is = pre ++ todo) (len : h.length = pre.length) :
    let z := boxRun (boxRows A b is ks) todo (chosen is h.reverse)
    let out := decisions (policy A b is ks) todo.length h
    out = (z.2.map answer).reverse ++ h ∧ chosen is out.reverse = z.1 := by
  induction todo generalizing pre h with
  | nil => simp [boxRun,decisions]
  | cons i rest ih =>
    have step (c : Bool) : chosen is (c::h).reverse =
        if c then insert i (chosen is h.reverse) else chosen is h.reverse := by
      rw [List.reverse_cons,split,chosen_step pre rest i _ c (by simpa using len)]
    let q := boxRows A b is ks (insert i (chosen is h.reverse))
    have test : propose (policy A b is ks) h = q := by
      rw [policy_signed,step]; rfl
    have r := ih (pre ++ [i]) (answer q::h) (by simp [split]) (by simp [len])
    rw [step] at r
    simp only [List.length_cons,decisions,test,boxRun,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact r

#print axioms policy_suffix
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

/-- The scan produces every bit, including failures, in reverse order.
Repeated indices agree with set insertion without a nodup hypothesis. -/
theorem policy_history (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ) :
    let z := boxRun (boxRows A b is ks) is ∅
    let out := decisions (policy A b is ks) is.length []
    out = (z.2.map answer).reverse ∧ chosen is out.reverse = z.1 := by
  have e : chosen is [] = ∅ := by cases is <;> simp [chosen]
  simpa only [List.reverse_nil,e,List.append_nil] using
    policy_suffix A b is ks is [] [] rfl rfl

#print axioms policy_history
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Decode the history to the exact face used by Astra's point routine. -/
theorem policy_packet (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let is := indices rs
    let p := policy (dense vs r rs) (right rs) is (boxCols vs r)
    let h := decisions p rs.length []
    let s := chosen is h.reverse
    h = ((boxRun (graphQuestion vs r rs) is ∅).2.map answer).reverse ∧
      packPoint vs r (normal (mask (dense vs r rs) s) (rhs (right rs) s)) = boxRoutine vs r rs := by
  intro rs is p h s
  have eq := policy_history (dense vs r rs) (right rs) is (boxCols vs r)
  dsimp only at eq
  rw [show is.length = rs.length from indices_size rs] at eq
  refine ⟨eq.1,?_⟩
  unfold s h p
  rw [eq.2]
  exact (box_budget all nd pos neg B r hb).1

#print axioms policy_packet
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem positions_bound (is : List ι) (i : ι) :
    (positions is i).length ≤ is.length ∧ ∀ j ∈ positions is i, j < is.length := by
  induction is with
  | nil => simp [positions]
  | cons a is ih =>
    rw [positions,List.length_cons]
    have bound : ∀ j ∈ (positions is i).map Nat.succ, j < is.length+1 := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact Nat.succ_lt_succ (ih.2 k hk)
    split
    · exact ⟨by rw [List.length_cons,List.length_map]; exact Nat.succ_le_succ ih.1,
        fun j h => (List.mem_cons.mp h).elim (fun e => by rw [e]; omega) (bound j)⟩
    · exact ⟨by rw [List.length_map]; exact ih.1.trans (Nat.le_succ _),bound⟩

#print axioms positions_bound
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem policy_bound (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let p := policy (dense vs r rs) (right rs) (indices rs) (boxCols vs r)
    let L := (height vs.length).size
    let T := boxScale vs.length r
    UnitBox.Small p.base L ∧ p.base.rows = 2*rs.length ∧ rs.length ≤ T ∧
      p.base.cols ≤ T ∧ L ≤ T ∧
      ∀ i, (p.slots i).length ≤ rs.length ∧ ∀ j ∈ p.slots i, j < rs.length := by
  intro rs p L T
  have base : p.base = graphQuestion vs r rs ∅ := by
    simp [p,policy,graphQuestion,boxRows,paired,target,LP.Face.sign]
  have dims := box_dims vs r rs ∅
  refine ⟨base.symm ▸ box_small rs (rows_small all nd pos neg B r hb) ∅,
    by rw [base]; exact dims.1,?_,?_,?_,?_⟩
  · apply (rows_bound vs pos neg B r).trans
    unfold T boxScale
    omega
  · rw [base]
    apply dims.2.2.trans
    unfold T boxScale
    omega
  · unfold L T boxScale
    omega
  · intro i
    have e (x : Ids rs) := positions_bound (indices rs) x
    simp only [indices_size] at e
    dsimp only [p,policy]
    split
    · exact e _
    · simp

#print axioms policy_bound
end CorrelationClustering.Astra.UnitBox
