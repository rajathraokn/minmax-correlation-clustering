import CorrelationClustering.AstraRetainCache

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Read a membership bit directly from a class list. -/
def listMaskBit (i : Fin n) : List (Fin n) → Bool × ℕ
  | [] => (false,1)
  | y::ys =>
    if vertexTest y i then (true,vertexFee n) else
    let a := listMaskBit i ys
    (a.1,vertexFee n+a.2)

theorem listMaskBit_spec (i : Fin n) (ys : List (Fin n)) :
    (listMaskBit i ys).1 = maskBit ys.toFinset i ∧
    (listMaskBit i ys).2 ≤ ys.length * vertexFee n + 1 := by
  induction ys with
  | nil => simp [listMaskBit,maskBit]
  | cons y ys ih =>
    rw [Bool.eq_iff_iff,maskBit_iff,List.mem_toFinset,List.mem_cons]
    rw [Bool.eq_iff_iff,maskBit_iff,List.mem_toFinset] at ih
    simp only [listMaskBit,vertexTest_spec,List.length_cons,Nat.succ_mul]
    split
    · next e => subst y; simp; omega
    · next e => simp only [Ne.symm e,false_or,ih.1]; exact ⟨trivial,by omega⟩

#print axioms listMaskBit_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- A shared list of indices drives the writer. Each emitted bit costs one
cell in addition to the membership scan. -/
def listMask (ys : List (Fin n)) :=
  let rows := (List.finRange n).map (fun i => listMaskBit i ys)
  (rows.map Prod.fst,(rows.map fun a => a.2 + 1).sum)

theorem listMask_spec (ys : List (Fin n)) (h : ys.length ≤ n) :
    (listMask ys).1 = packedMask ys.toFinset ∧ (listMask ys).2 ≤ packedMaskFee n := by
  simp only [listMask,packedMask,List.map_map,Function.comp_def]
  constructor
  · exact List.map_congr_left (fun i _ => (listMaskBit_spec i ys).1)
  · unfold packedMaskFee
    apply le_trans (Words.sum_le_length _ _ (2+n*vertexFee n) ?_) (by simp)
    intro i _
    have := (listMaskBit_spec i ys).2
    have := Nat.mul_le_mul_right (vertexFee n) h
    omega

#print axioms listMask_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Keep the actual class lists. Their finite-set interpretations occur
only in the correctness statement. -/
def listKeys : List (List (Fin n)) → (List (List (Fin n)) × List Tape) × ℕ
  | [] => (([],[]),0)
  | ys::rest =>
    let z := listKeys rest
    let key := listMask ys
    let a := packedSeen key.1 z.1.2
    (if a.1 then z.1 else (ys::z.1.1,key.1::z.1.2),z.2+(key.2+2+a.2))

theorem listKeys_spec (ls : List (List (Fin n))) (h : ∀ ys ∈ ls, ys.length ≤ n) :
    let a := listKeys ls
    let b := packedKeys (ls.map List.toFinset)
    (a.1.1.map List.toFinset,a.1.2) = b.1 ∧ a.2 ≤ b.2 := by
  induction ls with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons ys ls ih =>
    obtain ⟨e,c⟩ := ih (fun zs hz => h zs (by simp [hz]))
    obtain ⟨eq,b⟩ := listMask_spec ys (h ys (by simp))
    simp only [listKeys,List.map_cons,packedKeys,← e,eq]
    refine ⟨?_,Nat.add_le_add c (Nat.add_le_add (Nat.add_le_add_right b _) le_rfl)⟩
    split <;> rfl

#print axioms listKeys_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def listClass (xs : List (Fin n)) (U : Finset (Fin n))
    (look : Fin n → Option (Fin n) × ℕ) (c : Fin n) :=
  let lc := look c
  let rows := (enumerate xs U).map (fun v =>
    let lv := look v
    let t := labelTest lv.1 lc.1
    (v,t.1,lv.2+t.2))
  ((rows.filter (fun r => r.2.1)).map Prod.fst,lc.2+(rows.map (fun r => r.2.2)).sum)

theorem listClass_spec {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (look : Fin n → Option (Fin n) × ℕ) (c : Fin n) :
    let a := listClass xs U look c
    (a.1.toFinset,a.2) = classScan xs U look c ∧ a.1.length ≤ n := by
  refine ⟨rfl,?_⟩
  simp only [listClass,List.length_map]
  apply (List.length_filter_le _ _).trans
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (retainSize nd)

#print axioms listClass_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def listJobs (xs : List (Fin n)) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) :=
  ps.flatMap fun p => (enumerate xs p.2).map fun c =>
    listClass xs U (wireLabel p.1.val id) c

theorem listJobs_spec {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) :
    let rows := listJobs xs U ps
    ((rows.map Prod.fst).map List.toFinset,(rows.map Prod.snd).sum) = sourceJobs xs U ps ∧
    ∀ ys ∈ rows.map Prod.fst, ys.length ≤ n := by
  refine ⟨?_,?_⟩
  · simp only [listJobs,sourceJobs,List.map_flatMap,List.map_map,Function.comp_def]
    rfl
  · intro ys hy
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hy
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hrow
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    exact (listClass_spec nd U _ c).2

#print axioms listJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def listJobKeys (xs : List (Fin n)) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) :=
  let rows := listJobs xs U ps
  let keys := listKeys (rows.map Prod.fst)
  (keys.1,(rows.map Prod.snd).sum+keys.2)

theorem listJobKeys_spec {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) :
    let a := listJobKeys xs U ps
    let raw := sourceJobs xs U ps
    let b := packedKeys raw.1
    (a.1.1.map List.toFinset,a.1.2) = b.1 ∧ a.2 ≤ raw.2 + b.2 := by
  obtain ⟨e,h⟩ := listJobs_spec nd U ps
  obtain ⟨same,cost⟩ := listKeys_spec _ h
  rw [← e]
  exact ⟨same,Nat.add_le_add le_rfl cost⟩

#print axioms listJobKeys_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The mask writer consumes the lists returned by class scans. It produces
the recursive child sets in order and one stored mask per surviving key.
The bound includes label lookups, comparisons and mask emission. -/
theorem listLayerKeys_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let a := listJobKeys xs grid.1.2 grid.2
    let ps := layerSets xs get S m u L k M
    (a.1.1.map List.toFinset,a.1.2) = (ps,ps.map packedMask) ∧
    a.2 ≤ jobCap xs.length + xs.length^2 * maskCap xs.length := by
  intro grid a ps
  let raw := sourceJobs xs grid.1.2 grid.2
  obtain ⟨eq,b,jl,_⟩ := retainJobs_spec all nd get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  obtain ⟨same,cost⟩ := listJobKeys_spec nd grid.1.2 grid.2
  obtain ⟨keys,cap⟩ := packedKeys_spec hn raw.1 len
  have e : (distinctCount raw.1).1 = ps := by
    unfold raw
    rw [eq]
    simp only [ps,layerSets,← sourceGrid_spec,viewWork,viewPass,grid,List.map_map,Function.comp_def]
  rw [e] at keys
  rw [sq,Nat.mul_assoc]
  exact ⟨same.trans keys,cost.trans (Nat.add_le_add b (cap.trans (Nat.mul_le_mul_right _ len)))⟩

#print axioms listLayerKeys_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
