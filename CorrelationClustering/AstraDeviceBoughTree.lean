import CorrelationClustering.AstraDeviceGraftTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def boughHit (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :=
  decide (p ∈ es) || decide (p.swap ∈ es)

theorem bough_hit (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    boughHit es p = true ↔ graftHas es p.1 p.2 := by
  simp [boughHit, graftHas, Prod.swap]

def boughPair (p : Fin n × Fin n) := s(p.1,p.2)

theorem bough_mem (qs : List (Fin n × Fin n)) (p : Fin n × Fin n) :
    boughHit (qs.map rankEdge) (rankEdge p) = true ↔ boughPair p ∈ qs.map boughPair := by
  rw [bough_hit]
  induction qs with
  | nil => simp [graftHas]
  | cons q qs ih =>
    simp only [List.map_cons,List.mem_cons,← ih]
    simp only [graftHas,List.mem_cons,rankEdge,Prod.mk.injEq,Fin.val_inj,boughPair,Sym2.eq_iff]
    tauto

def boughStep (es a : List (ℕ × ℕ)) (p : ℕ × ℕ) :=
  if boughHit es p && !boughHit a p then p :: a else a

theorem bough_collect (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) (ok : graftValid es F)
    (ps : List (Fin n × Fin n)) :
    ∃ qs : List (Fin n × Fin n),
      (ps.map rankEdge).reverse.foldl (boughStep es) [] = qs.map rankEdge ∧
      qs.map boughPair = (Mix.collect F (ps.map boughPair)).1 := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨qs,ha,hb⟩ := ih
    have e : boughHit es (rankEdge p) = true ↔ boughPair p ∈ F :=
      (bough_hit _ _).trans (ok _ _)
    simp only [List.map_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,ha,boughStep,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,e,bough_mem,hb,Mix.collect]
    split
    · exact ⟨p :: qs,rfl,by rw [List.map_cons,hb]⟩
    · exact ⟨qs,rfl,hb⟩

def boughEdges (m : ℕ) (es : List (ℕ × ℕ)) :=
  ((List.range m).product (List.range m)).reverse.foldl (boughStep es) []

theorem bough_edges (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) (ok : graftValid es F) :
    ∃ qs : List (Fin n × Fin n), boughEdges n es = qs.map rankEdge ∧
      qs.map boughPair = (Mix.edges (List.finRange n) F).1 := by
  have h := bough_collect es F ok ((List.finRange n).product (List.finRange n))
  rw [rank_pairs,List.map_coe_finRange] at h
  exact h

theorem bough_tree (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    let es := graftTree (packedMask H) u (stretchRows (denseRows read))
    ∃ qs : List (Fin n × Fin n), boughEdges n es = qs.map rankEdge ∧
      qs.map boughPair = (Mix.edges vs F).1 ∧ (qs.map boughPair).Nodup ∧
      (qs.map boughPair).toFinset = F := by
  intro vs get Q F es
  obtain ⟨qs,ha,hb⟩ := bough_edges es F (graft_tree read H u)
  obtain ⟨nd,eq,_⟩ := Mix.edges_spec (xs := vs) (fun _ => List.mem_finRange _) F
  exact ⟨qs,ha,hb,hb.symm ▸ nd,by rw [hb]; exact eq⟩

theorem bough_sublist (es ps a : List (ℕ × ℕ)) :
    (ps.foldl (boughStep es) a).Sublist (ps.reverse ++ a) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply (ih _).trans
    apply List.Sublist.append_left
    simp only [boughStep]
    split
    · exact List.Sublist.refl _
    · exact List.sublist_cons_of_sublist p (List.Sublist.refl _)

theorem bough_empty (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) (ok : graftValid es F)
    (bound : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    boughEdges n es = [] ↔ es = [] := by
  obtain ⟨qs,ha,hb⟩ := bough_edges es F ok
  have eq := (Mix.edges_spec (xs := List.finRange n) (fun _ => List.mem_finRange _) F).2.1
  rw [← hb] at eq
  rw [ha,List.map_eq_nil_iff]
  constructor
  · intro h
    rw [h,List.map_nil,List.toFinset_nil] at eq
    by_contra hn
    obtain ⟨⟨i,j⟩,hp⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hi,hj⟩ := bound _ hp
    have H := (ok ⟨i,hi⟩ ⟨j,hj⟩).mp (Or.inl hp)
    rw [← eq] at H
    exact Finset.notMem_empty _ H
  · intro h
    by_contra hn
    obtain ⟨⟨i,j⟩,hp⟩ := List.exists_mem_of_ne_nil _ hn
    have H : s(i,j) ∈ F := by
      rw [← eq,List.mem_toFinset]
      exact List.mem_map_of_mem hp
    have e := (ok i j).mpr H
    simp [h,graftHas] at e

theorem bough_live (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let bs := packedMask H
    let qs := denseRows read
    boughEdges n (graftTree bs u (stretchRows qs)) = [] ↔ limbCount u bs qs ≤ 1 := by
  intro bs qs
  have e : graftTree bs u (stretchRows qs) = [] ↔ limbCount u bs qs ≤ 1 := graft_live read H u
  rw [← e]
  apply bough_empty _ _ (graft_tree read H u)
  intro p hp
  have h := (graft_sublist _ (List.range bs.length,[])).subset hp
  simp only [List.append_nil,List.mem_reverse,bs,qs,rank_tree] at h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact ⟨q.1.isLt,q.2.isLt⟩

theorem bough_query (read : Query (Fin n)) (H : Finset (Fin n)) (u K : ℕ)
    (d : Fin n → Fin n → ℚ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    let es := graftTree (packedMask H) u (stretchRows (denseRows read))
    ∃ qs : List (Fin n × Fin n), boughEdges n es = qs.map rankEdge ∧
      Mix.query read d (qs.map boughPair) K = (Mix.prepare vs read d F K).1 ∧
      values (Mix.query read (distance (values read)) (qs.map boughPair) K) =
        update (values read) F K := by
  intro vs get Q F es
  obtain ⟨qs,ha,hb,nd,eq⟩ := bough_tree read H u
  refine ⟨qs,ha,?_,?_⟩
  · rw [hb]; rfl
  · rw [Mix.query_eq _ _ _ nd,eq]

#print axioms bough_hit
#print axioms bough_mem
#print axioms bough_collect
#print axioms bough_edges
#print axioms bough_tree
#print axioms bough_sublist
#print axioms bough_empty
#print axioms bough_live
#print axioms bough_query
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
