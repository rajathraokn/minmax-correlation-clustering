import CorrelationClustering.AstraBoxFront
import CorrelationClustering.AstraBoxSparseGraph
import CorrelationClustering.AstraDeviceOffsetIndex

namespace CorrelationClustering.Astra.UnitBox
open LP Exec.Bits.Radial.Device
variable {n : ℕ}

def frontAdj (pos neg : Fin n → Finset (Fin n)) (x : Fin n) : FrontRow :=
  ((LP.neighbors (List.finRange n) (pos x)).map Fin.val,
   (LP.neighbors (List.finRange n) (neg x)).map Fin.val)

theorem front_degree (N : Finset (Fin n)) :
    (LP.neighbors (List.finRange n) N).length = N.card := by
  have nd := (List.nodup_finRange n).filter (fun x => decide (x ∈ N))
  have eq : (LP.neighbors (List.finRange n) N).toFinset = N := by
    ext x
    simp [LP.neighbors]
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)

theorem front_block (pos neg : Fin n → Finset (Fin n)) (r B : ℕ) (x : Fin n) :
    let vs := List.finRange n
    frontBlock n B x.val (frontAdj pos neg x) =
      (LP.top vs pos neg B x).map (sparseRow vs r) := by
  intro vs
  have e (y : Fin n) :
      colAddress vs r ([],x,y,x,y) = frontIndex n x.val y.val := offset_index r x y
  simp only [frontBlock,frontAdj,LP.top,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,sparseRow,List.length_map,front_degree,
    ← List.map_coe_finRange,e,vs]

def frontGraph (pos neg : Fin n → Finset (Fin n)) :=
  (List.finRange n).map (frontAdj pos neg)

theorem front_rows (pos neg : Fin n → Finset (Fin n)) (r B : ℕ) :
    let vs := List.finRange n
    frontRows (frontGraph pos neg) B =
      (vs.flatMap (LP.top vs pos neg B)).map (sparseRow vs r) := by
  intro vs
  rw [frontRows,frontGraph,List.length_map,List.length_finRange,← List.map_coe_finRange,
    List.flatMap_map,List.map_flatMap]
  unfold vs
  congr 1
  funext x
  simpa [List.getElem?_map] using front_block pos neg r B x

def frontRest (pos : Fin n → Finset (Fin n)) (r B : ℕ) :=
  let vs := List.finRange n
  ((words vs r).flatMap fun h => quad vs (geometry vs h) ++
    if h.length < r then quad vs (advance vs pos B h) else []).map (sparseRow vs r)

theorem front_trial (pos neg : Fin n → Finset (Fin n)) (r B : ℕ)
    (hb : B ≤ (List.finRange n).length) :
    (sparseTrial (fun i => List.mem_finRange i) (List.nodup_finRange n) pos neg r B hb).rows =
      frontRows (frontGraph pos neg) B ++ frontRest pos r B := by
  rw [front_rows pos neg r B]
  simp only [sparseTrial,rows,List.map_append,frontRest]

theorem front_graph (pos neg : Fin n → Finset (Fin n)) (r k : ℕ) (hk : k ≤ n) :
    let vs := List.finRange n
    let ts := sparseTrials (fun i => List.mem_finRange i) (List.nodup_finRange n) pos neg r k
    FrontOK (frontGraph pos neg) ts ∧ ts.map SparseTrial.key = graphKeys vs pos neg r k := by
  intro vs ts
  refine ⟨?_,(sparse_graph (fun i => List.mem_finRange i) (List.nodup_finRange n)
    pos neg r k (by simpa using hk)).1⟩
  intro b t hit
  rw [show ts = sparseTrials (fun i => List.mem_finRange i) (List.nodup_finRange n)
    pos neg r k from rfl,sparseTrials,List.getElem?_map] at hit
  by_cases le : b < k+1
  · have hb : b ≤ (List.finRange n).length := by rw [List.length_finRange]; omega
    rw [List.getElem?_eq_getElem (by simpa using le),List.getElem_range,Option.map_some,
      Option.some.injEq] at hit
    subst t
    rw [front_trial,min_eq_left hb,← front_length (frontGraph pos neg) b,List.drop_left]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt le)] at hit
    contradiction

theorem front_size (pos neg : Fin n → Finset (Fin n)) :
    (frontGraph pos neg).length = n ∧
    ∀ a ∈ frontGraph pos neg, (a.1.length ≤ n ∧ ∀ j ∈ a.1, j < n) ∧
      (a.2.length ≤ n ∧ ∀ j ∈ a.2, j < n) := by
  have small (N : Finset (Fin n)) :
      let js := (LP.neighbors (List.finRange n) N).map Fin.val
      js.length ≤ n ∧ ∀ j ∈ js, j < n := by
    intro js
    constructor
    · unfold js
      rw [List.length_map,front_degree]
      simpa only [Fintype.card_fin] using Finset.card_le_univ N
    · intro j hj
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
      exact x.isLt
  refine ⟨by simp [frontGraph],?_⟩
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨small (pos x),small (neg x)⟩

#print axioms front_degree
#print axioms front_block
#print axioms front_rows
#print axioms front_trial
#print axioms front_graph
#print axioms front_size
end CorrelationClustering.Astra.UnitBox
