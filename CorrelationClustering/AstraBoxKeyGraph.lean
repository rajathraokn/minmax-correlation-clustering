import CorrelationClustering.AstraBoxPoint
import CorrelationClustering.AstraBoxKeys

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem key_slots {n : ℕ} (f : ι → KeyRow n) (xs : List ι) (i : ι)
    (inj : ∀ j ∈ xs, (f j).1 = (f i).1 ↔ j = i) :
    keySlots (xs.map f) (f i).1 = positions xs i := by
  induction xs with
  | nil => simp [keySlots,positions]
  | cons j xs ih =>
    have e := ih (fun k h => inj k (List.mem_cons_of_mem _ h))
    have hj := inj j List.mem_cons_self
    unfold keySlots at e ⊢
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    simp only [Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.map_some,Option.some.injEq,hj,e,positions,decide_eq_true_eq]

#print axioms key_slots
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

def keyData (A : Matrix ι κ ℤ) (b : ι → ℤ) (xs : List ι) (ks : List κ) :=
  xs.map fun i => (xs.idxOf i,(fun j : Fin ks.length => A i (ks.get j)),b i)

theorem key_plan (A : Matrix ι κ ℤ) (b : ι → ℤ) (xs : List ι) (ks : List κ) :
    policyRows (policy A b xs ks) = keyExpansion (keyData A b xs ks) := by
  let f : ι → KeyRow ks.length :=
    fun i => (xs.idxOf i,(fun j => A i (ks.get j)),b i)
  let ids := [false,true].product xs
  let g : Bool × ι → IndexedRow ks.length :=
    fun t => (if t.1 then positions xs t.2 else [],(f t.2).2)
  have he : policyRows (policy A b xs ks) = ids.map g := by
    have e := List.map_ofFn ids.get g
    rw [List.ofFn_get] at e
    exact e.symm
  rw [he]
  change ids.map g = keyExpansion (xs.map f)
  simp only [ids,List.product,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.map_map,Function.comp_def,keyExpansion]
  congr 1
  apply List.map_congr_left
  intro i hi
  have eq := key_slots f xs i (fun j hj => List.idxOf_inj hj hi)
  rw [eq]
  rfl

#print axioms key_plan
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

def directInput (A : Matrix ι κ ℤ) (b : ι → ℤ) (xs : List ι) (ks : List κ) : KeyInput :=
  ⟨policy A b xs ks,keyData A b xs ks,key_plan A b xs ks⟩

theorem key_data (A : Matrix ι κ ℤ) (b : ι → ℤ) (xs : List ι) (ks : List κ) :
    let q := directInput A b xs ks
    q.data.length = xs.length ∧ ∀ x ∈ q.data, x.1 < xs.length := by
  intro q
  constructor
  · simp [q,directInput,keyData]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show x ∈ keyData A b xs ks from hx)
    exact List.idxOf_lt_length_iff.mpr hi

#print axioms key_data
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- One row per occurrence suffices as input for the signed point machine. -/
theorem key_graph (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let A := dense vs r rs
    let b := right rs
    let ks := boxCols vs r
    let is := indices rs
    let q := directInput A b is ks
    let L := (height vs.length).size
    let T := boxScale vs.length r
    let last := lastSystem q.plan q.data.length
    UnitBox.Small q.plan.base L ∧ (∀ x ∈ q.data, x.1 < q.data.length) ∧
      q.data.length ≤ T ∧ q.plan.base.cols ≤ T ∧ L ≤ T ∧
      (Feasible last ↔ Hit A b ∅) ∧ Agrees last ks (boxSolve A b is ks) := by
  intro rs A b ks is q L T last
  obtain ⟨small,_,hm,hn,hl,_⟩ := policy_bound all nd pos neg B r hb
  obtain ⟨len,keys⟩ := key_data A b is ks
  have eq : q.data.length = rs.length := len.trans (indices_size rs)
  refine ⟨small,?_,eq.le.trans hm,hn,hl,?_⟩
  · rw [show q.data.length = is.length from len]
    exact keys
  · unfold last
    rw [eq]
    exact graph_point all nd pos neg B r hb

#print axioms key_graph
end CorrelationClustering.Astra.UnitBox
