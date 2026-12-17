import CorrelationClustering.AstraDeviceRankTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem sift_step {α : Type} (le : α → α → Bool) (a : List α) (x : α) :
    (rankStep le a x).Perm (x :: a) := by
  unfold rankStep
  exact List.perm_middle.trans ((List.perm_append_comm.trans
    (List.filter_append_perm (le x) a)).cons x)

theorem sift_fold {α : Type} (le : α → α → Bool) (xs a : List α) :
    (xs.foldl (rankStep le) a).Perm (xs.reverse ++ a) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (ih _).trans ((sift_step le a x).append_left _)

theorem sift_prefix {α : Type} (le : α → α → Bool) (xs : List α) (j : ℕ) :
    ((xs.take j).foldl (rankStep le) []).Perm (xs.take j) := by
  have h := sift_fold le (xs.take j) []
  rw [List.append_nil] at h
  exact h.trans (List.reverse_perm _)

theorem sift_front (bs : Tape) (u : ℕ) (xs : List ℚ) :
    ((rankTree bs u xs).map Prod.fst).toFinset = (rankRoots bs u xs).toFinset := by
  let ids := rankRoots bs u xs
  have e := sift_fold (rankLE bs.length xs) (ids.product ids).reverse []
  rw [List.reverse_reverse,List.append_nil] at e
  have p : ((rankTree bs u xs).map Prod.fst).Perm ((ids.product ids).map Prod.fst) := e.map Prod.fst
  ext i
  rw [List.mem_toFinset,List.mem_toFinset,p.mem_iff]
  change i ∈ (ids.product ids).map Prod.fst ↔ i ∈ ids
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h
    exact (List.mem_product.mp hp).1
  · intro h
    exact List.mem_map.mpr ⟨(i,i),List.mem_product.mpr ⟨h,h⟩,rfl⟩

theorem sift_count (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let bs := packedMask H
    let qs := denseRows read
    let edges := rankTree bs u (stretchRows qs)
    (edges.map Prod.fst).toFinset.card = limbCount u bs qs := by
  intro bs qs edges
  unfold edges bs qs
  have e (Q : Finset (Fin n)) : (distancePoints Q).toFinset = Q.image Fin.val := by
    ext x
    simp [distancePoints,enumerate]
  rw [sift_front,rank_roots,limb_count,e,Finset.card_image_of_injective _ Fin.val_injective]

theorem sift_budget {α : Type} (le : α → α → Bool) (xs : List α) (j : ℕ) (enc : α → Tape) :
    let a := ((xs.take j).foldl (rankStep le) []).map enc
    let b := (xs.take j).map enc
    2*(a.map List.length).sum + 2*a.length = 2*(b.map List.length).sum + 2*b.length := by
  intro a b
  have p : a.Perm b := (sift_prefix le xs j).map enc
  rw [p.length_eq,(p.map List.length).sum_eq]

#print axioms sift_step
#print axioms sift_fold
#print axioms sift_prefix
#print axioms sift_front
#print axioms sift_count
#print axioms sift_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
