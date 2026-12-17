import CorrelationClustering.AstraBoxSparse
import CorrelationClustering.AstraBoxAddressGraph

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem sparse_index {α β : Type*} [DecidableEq α] [DecidableEq β] (xs : List α)
    (f : α → β) (x : α) (ok : ∀ a ∈ xs, f a = f x ↔ a = x) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have h := ok a List.mem_cons_self
    by_cases he : a = x
    · subst a; simp
    · have hn := mt h.mp he
      simp [List.idxOf_cons,he,hn,Ne.symm he,Ne.symm hn,e]

theorem sparse_address (r : ℕ) (a b : Col V) (ha : a ∈ (columns vs r).toFinset)
    (hb : b ∈ (columns vs r).toFinset) :
    colAddress vs r a = colAddress vs r b ↔ a = b := by
  rw [colAddress,colAddress,dif_pos ha,dif_pos hb,
    List.idxOf_inj (box_cols_all vs r _) (box_cols_all vs r _)]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def sparseRow (vs : List V) (r : ℕ) (x : LP.Row V) : SparseRow :=
  (x.terms.map (fun p => (p.1,colAddress vs r p.2)),x.bound)

theorem sparse_inject (all : ∀ i, i ∈ vs) (r : ℕ) (xs : List (LP.Row V))
    (small : LP.Small vs.length r xs) (i j : Ids xs) :
    sparseRow vs r i.1 = sparseRow vs r j.1 ↔ i = j := by
  have inv (k : Ids xs) :
      ((sparseRow vs r k.1).1.map fun p => (p.1,((boxCols vs r)[p.2]?).map Subtype.val)) =
        k.1.terms.map (fun p => (p.1,some p.2)) := by
    rw [sparseRow,List.map_map]
    apply List.map_congr_left
    intro p hp
    have short := ((small k.1 (List.mem_toFinset.mp k.2)).2.2 p hp).2
    have h := List.mem_toFinset.mpr ((columns_spec all r p.2).mpr short)
    simp only [Function.comp_def,colAddress,dif_pos h,List.getElem?_idxOf (box_cols_all vs r _),
      Option.map_some]
  constructor
  · intro eq
    have e := inv i
    rw [eq,inv j] at e
    have inj : Function.Injective (fun p : ℤ × Col V => (p.1,some p.2)) := by
      intro a b h
      exact Prod.ext (Prod.mk.inj h).1 (Option.some.inj (Prod.mk.inj h).2)
    have terms : j.1.terms = i.1.terms := List.map_injective_iff.mpr inj e
    have rhs : i.1.bound = j.1.bound := congrArg Prod.snd eq
    apply Subtype.ext
    cases i with | mk a ha =>
      cases j with | mk b hb =>
        cases a; cases b
        simp_all only [LP.Row.mk.injEq]
  · rintro rfl; rfl

theorem sparse_cell (all : ∀ i, i ∈ vs) (r : ℕ) (xs : List (LP.Row V))
    (small : LP.Small vs.length r xs) (i : Ids xs) (j : Fin (boxCols vs r).length) :
    sparseEntry (sparseRow vs r i.1) j.val = dense vs r xs i ((boxCols vs r).get j) := by
  let c := (boxCols vs r).get j
  have e : colAddress vs r c.1 = j.val := by
    rw [colAddress,dif_pos c.2]
    exact List.idxOf_getElem (List.nodup_dedup _) _ _
  change (List.map _ _).sum = entry c.1 i.1.terms
  unfold entry
  apply congrArg List.sum
  simp only [sparseRow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  have h := List.mem_toFinset.mpr ((columns_spec all r p.2).mpr
    ((small i.1 (List.mem_toFinset.mp i.2)).2.2 p hp).2)
  rw [← e,if_congr (sparse_address r _ _ c.2 h) rfl rfl]

theorem sparse_data (all : ∀ i, i ∈ vs) (r : ℕ) (xs : List (LP.Row V))
    (small : LP.Small vs.length r xs) :
    sparseKeys (boxCols vs r).length (xs.map (sparseRow vs r)) =
      keyData (dense vs r xs) (right xs) (indices xs) (boxCols vs r) := by
  let f := fun i : Ids xs => sparseRow vs r i.1
  have back : (indices xs).map f = xs.map (sparseRow vs r) := by
    rw [indices,List.map_map]
    exact List.attach_map_val (l := xs) (f := sparseRow vs r)
  rw [← back,sparseKeys,List.map_map,keyData]
  refine List.map_congr_left (l := indices xs) ?_
  intro i _
  apply Prod.ext
  · have eq (j : Ids xs) (_ : j ∈ indices xs) : f j = f i ↔ j = i := sparse_inject all r xs small j i
    exact sparse_index (indices xs) f i eq
  · exact Prod.ext (funext (sparse_cell all r xs small i)) rfl

def sparseTrial (all : ∀ i, i ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ vs.length) : SparseTrial :=
  ⟨graphKey vs pos neg r B,(rows vs pos neg B r).map (sparseRow vs r),
    sparse_data all r _ (rows_small all nd pos neg B r hb)⟩

theorem sparse_limit (all : ∀ i, i ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ vs.length) :
    SparseLimit (sparseTrial all nd pos neg r B hb) (boxScale vs.length r + vs.length + 3) := by
  let rs := rows vs pos neg B r
  let T := boxScale vs.length r
  obtain ⟨_,_,len,cols,_⟩ := policy_bound all nd pos neg B r hb
  change rs.length ≤ T at len
  change (boxCols vs r).length ≤ T at cols
  change (boxCols vs r).length ≤ T + vs.length + 3 ∧
    (rs.map (sparseRow vs r)).length ≤ T + vs.length + 3 ∧
    ∀ x ∈ rs.map (sparseRow vs r), _
  rw [List.length_map]
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,b,v⟩ := rows_small all nd pos neg B r hb a ha
  simp only [sparseRow,List.length_map]
  refine ⟨by omega,by omega,?_⟩
  intro p hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have z := (v t ht).1
  have u := col_address (vs := vs) r t.2
  exact ⟨z.trans (by omega),u.trans (by omega)⟩

def sparseTrials (all : ∀ i, i ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r k : ℕ) :=
  (List.range (k+1)).map fun b =>
    sparseTrial all nd pos neg r (min b vs.length) (min_le_right _ _)

theorem sparse_graph (all : ∀ i, i ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ vs.length) :
    let ts := sparseTrials all nd pos neg r k
    ts.map SparseTrial.key = graphKeys vs pos neg r k ∧ ts.length = k+1 ∧
      ∀ t ∈ ts, SparseLimit t (boxScale vs.length r + vs.length + 3) := by
  intro ts
  refine ⟨?_,by simp [ts,sparseTrials],?_⟩
  · unfold ts sparseTrials graphKeys
    rw [List.map_map]
    apply List.map_congr_left
    intro b hb
    have le := (Nat.le_of_lt_succ (List.mem_range.mp hb)).trans hk
    simp only [Function.comp_def,sparseTrial,min_eq_left le]
  · intro t ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact sparse_limit all nd pos neg _ _ _

#print axioms sparse_index
#print axioms sparse_address
#print axioms sparse_inject
#print axioms sparse_cell
#print axioms sparse_data
#print axioms sparse_limit
#print axioms sparse_graph
end CorrelationClustering.Astra.UnitBox
