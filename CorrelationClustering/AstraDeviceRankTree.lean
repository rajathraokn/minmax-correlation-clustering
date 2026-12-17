import CorrelationClustering.AstraDeviceTipRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rankRoots (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  let ids := trunkPack bs.length u xs (flagPoints bs)
  (List.range bs.length).filter fun i => decide (i ∈ ids)

theorem rank_roots (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    rankRoots (packedMask H) u (stretchRows (denseRows read)) = distancePoints Q := by
  intro vs get Q
  have len : (packedMask H).length = n := by simp [packedMask]
  rw [rankRoots,len,flag_points,← List.map_coe_finRange,List.filter_map]
  conv => rhs; unfold distancePoints enumerate
  have h := (trunk_pack read H u).1
  have e (i : Fin n) : i.val ∈ trunkPack n u (stretchRows (denseRows read)) (distancePoints H)
      ↔ i ∈ Q := by
    rw [← List.mem_toFinset,h]
    simp [Q,vs,get,Fin.val_inj]
  simp only [Function.comp_def,e]

def rankEdge (p : Fin n × Fin n) := (p.1.val,p.2.val)

theorem rank_pairs (xs ys : List (Fin n)) :
    (xs.product ys).map rankEdge = (xs.map Fin.val).product (ys.map Fin.val) := by
  simp only [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,rankEdge]

def rankWeight (n : ℕ) (xs : List ℚ) (p : ℕ × ℕ) :=
  xs[squareIndex n p.1 p.2]?.getD 0

def rankLE (n : ℕ) (xs : List ℚ) (a b : ℕ × ℕ) := decide (rankWeight n xs a ≤ rankWeight n xs b)

theorem rank_order (read : Query (Fin n)) (Q : Finset (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let qs := distancePoints Q
    (sortedPairs vs get Q).map rankEdge =
      (qs.product qs).mergeSort (rankLE n (stretchRows (denseRows read))) := by
  intro vs get qs
  let ps := (enumerate vs Q).product (enumerate vs Q)
  let f := fun t : (Fin n × Fin n) × (Fin n × Fin n) => (edgeProbe get t.1 t.2).2
  have upper (p) : f p ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ p)
  have cap (a b) : (edgeProbe get a b).2 ≤ Finset.univ.sup f :=
    upper (a,b)
  have eq := (meterSort_spec (edgeProbe get) _ cap ps.length ps).1
  change (meterSort (edgeProbe get) ps.length ps).1.1.map rankEdge = _
  rw [eq,(sortCount_spec _ _ ps le_rfl).1]
  have pairs : qs.product qs = ps.map rankEdge := (rank_pairs (enumerate vs Q) (enumerate vs Q)).symm
  rw [pairs]
  apply List.map_mergeSort
  intro a _ b _
  simp only [edgeProbe,leRat_eq,rankLE,rankWeight,rankEdge,choice_distance,get,vs]

-- Claude Fable 5.2 supplied rank_one and rank_run.
def rankStep {α : Type} (le : α → α → Bool) (ys : List α) (x : α) : List α :=
  (ys.filter fun y => !(le x y)) ++ x :: (ys.filter fun y => le x y)

theorem rank_one {α : Type} (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (x : α) (xs : List α) :
    rankStep le (xs.mergeSort le) x = (x::xs).mergeSort le := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons trans total x xs
  have hs := List.sorted_mergeSort trans total (x :: xs)
  rw [h₁] at hs
  have h₄ : ∀ b, b ∈ l₂ → le x b = true := by
    intro b hb
    have hp := (List.pairwise_append.mp hs).2.1
    exact (List.pairwise_cons.mp hp).1 b hb
  have e1 : l₁.filter (fun y => !(le x y)) = l₁ :=
    List.filter_eq_self.mpr (fun b hb => h₃ b hb)
  have e2 : l₂.filter (fun y => !(le x y)) = [] :=
    List.filter_eq_nil_iff.mpr (fun b hb h => by
      have h' : (!(le x b)) = true := h
      rw [h₄ b hb] at h'
      exact absurd h' (by decide))
  have e3 : l₁.filter (fun y => le x y) = [] :=
    List.filter_eq_nil_iff.mpr (fun b hb h => by
      have h' : (!(le x b)) = true := h₃ b hb
      rw [show le x b = true from h] at h'
      exact absurd h' (by decide))
  have e4 : l₂.filter (fun y => le x y) = l₂ :=
    List.filter_eq_self.mpr (fun b hb => h₄ b hb)
  rw [h₁, h₂]
  unfold rankStep
  rw [List.filter_append, List.filter_append, e1, e2, e3, e4,
    List.append_nil, List.nil_append]

theorem rank_run {α : Type} (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (xs : List α) :
    xs.reverse.foldl (rankStep le) [] = xs.mergeSort le := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      rank_one le trans total]

def rankTree (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  let ids := rankRoots bs u xs
  (ids.product ids).reverse.foldl (rankStep (rankLE bs.length xs)) []

theorem rank_tree (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    rankTree (packedMask H) u (stretchRows (denseRows read)) =
      (sortedPairs vs get Q).map rankEdge := by
  intro vs get Q
  have len : (packedMask H).length = n := by simp [packedMask]
  rw [rankTree,len,rank_roots,rank_order read Q,rank_run]
  · intro a b c
    simp only [rankLE,decide_eq_true_eq]
    exact le_trans
  · intro a b
    simp only [rankLE,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _

#print axioms rank_roots
#print axioms rank_pairs
#print axioms rank_order
#print axioms rank_one
#print axioms rank_run
#print axioms rank_tree
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
