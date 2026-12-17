import CorrelationClustering.AstraDeviceSiftCount

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def graftRows (f : Fin n → Fin n) :=
  (List.finRange n).map fun i => (f i).val

theorem graft_read (f : Fin n → Fin n) (x : Fin n) :
    (graftRows f)[x.val]?.getD 0 = (f x).val := by
  simp [graftRows,List.getElem?_map]

theorem graft_map (f : Fin n → Fin n) (x y : Fin n) :
    (graftRows f).map (fun i => if i = (f y).val then (f x).val else i) =
      graftRows (mergeRep f x y) := by
  simp only [graftRows,List.map_map,Function.comp_def,mergeRep,Fin.val_inj]
  apply List.map_congr_left
  intro i _
  split <;> rfl

abbrev GraftState := List ℕ × List (ℕ × ℕ)

def graftStep (a : GraftState) (p : ℕ × ℕ) : GraftState :=
  let x := a.1[p.1]?.getD 0
  let y := a.1[p.2]?.getD 0
  if x = y then a else (a.1.map (fun i => if i = y then x else i),p :: a.2)

theorem graft_step (f : Fin n → Fin n) (es : List (ℕ × ℕ)) (x y : Fin n) :
    graftStep (graftRows f,es) (rankEdge (x,y)) =
      if f x = f y then (graftRows f,es) else
        (graftRows (mergeRep f x y),rankEdge (x,y) :: es) := by
  simp only [graftStep,rankEdge,graft_read,graft_map,Fin.val_inj]

def graftHas (es : List (ℕ × ℕ)) (i j : ℕ) := (i,j) ∈ es ∨ (j,i) ∈ es

def graftValid (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) :=
  ∀ i j : Fin n, graftHas es i.val j.val ↔ s(i,j) ∈ F

theorem graft_insert (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) (x y : Fin n)
    (ok : graftValid es F) :
    graftValid (rankEdge (x,y) :: es) (insert s(x,y) F) := by
  intro i j
  rw [Finset.mem_insert,← ok i j,Sym2.eq_iff]
  simp only [graftHas,List.mem_cons,rankEdge,Prod.mk.injEq,Fin.val_inj]
  tauto

theorem graft_scan (ps : List (Fin n × Fin n)) (f : Fin n → Fin n)
    (es : List (ℕ × ℕ)) (F : Finset (Sym2 (Fin n))) (ok : graftValid es F) :
    let a := (ps.map rankEdge).foldl graftStep (graftRows f,es)
    a.1 = graftRows (kruskal ps F f).2 ∧ graftValid a.2 (kruskal ps F f).1 := by
  induction ps generalizing f es F with
  | nil => exact ⟨rfl,ok⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.map_cons,List.foldl_cons,graft_step,kruskal]
    split
    · exact ih f es F ok
    · exact ih _ _ _ (graft_insert es F x y ok)

def graftTree (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  ((rankTree bs u xs).foldl graftStep (List.range bs.length,[])).2

theorem graft_tree (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let es := graftTree (packedMask H) u (stretchRows (denseRows read))
    graftValid es (tapeTree vs get Q).1 := by
  intro vs get Q es
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have len : (packedMask H).length = n := by simp [packedMask]
  have init : List.range n = graftRows (n := n) id := by
    rw [← List.map_coe_finRange]; rfl
  let ps := sortedPairs vs get Q
  have e : (tapeTree vs get Q).1 = (kruskal ps ∅ id).1 :=
    (tapeTree_spec all get Q).1.trans (sweep_spec all ps ∅ id).1
  unfold es
  rw [graftTree,len,rank_tree,e,init]
  exact (graft_scan ps id [] ∅ (by simp [graftValid,graftHas])).2

theorem graft_sublist (ps : List (ℕ × ℕ)) (a : GraftState) :
    ((ps.foldl graftStep a).2).Sublist (ps.reverse ++ a.2) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply (ih _).trans
    apply List.Sublist.append_left
    simp only [graftStep]
    split
    · exact List.sublist_cons_of_sublist p (List.Sublist.refl _)
    · exact List.Sublist.refl _

theorem graft_bound (ps : List (ℕ × ℕ)) (a : GraftState) (m : ℕ)
    (h : ∀ i ∈ a.1, i ≤ m) :
    (ps.foldl graftStep a).1.length = a.1.length ∧
      ∀ i ∈ (ps.foldl graftStep a).1, i ≤ m := by
  induction ps generalizing a with
  | nil => exact ⟨rfl,h⟩
  | cons p ps ih =>
    have hv : a.1[p.1]?.getD 0 ≤ m := by
      cases e : a.1[p.1]? with
      | none => exact Nat.zero_le _
      | some x => exact h x (List.mem_of_getElem? e)
    rw [List.foldl_cons,graftStep]
    split
    · exact ih a h
    · refine (ih _ ?_).imp_left fun l => l.trans (List.length_map _)
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      split
      · exact hv
      · exact h x hx

theorem graft_keep (ps : List (ℕ × ℕ)) (a : GraftState) (h : a.2 ≠ []) :
    (ps.foldl graftStep a).2 ≠ [] := by
  induction ps generalizing a with
  | nil => exact h
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [graftStep]
    split
    · exact h
    · exact List.cons_ne_nil _ _

theorem graft_diag (ps : List (Fin n × Fin n)) :
    ((ps.map rankEdge).foldl graftStep (graftRows (n := n) id,[])).2 = [] ↔
      ∀ p ∈ ps, p.1 = p.2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [List.map_cons,List.foldl_cons,graft_step]
    by_cases h : x = y
    · rw [if_pos (show id x = id y from h),ih]
      simp [h]
    · rw [if_neg (show ¬ id x = id y from h)]
      exact iff_of_false (graft_keep _ _ (List.cons_ne_nil _ _)) (fun e => h (e _ List.mem_cons_self))

theorem graft_live (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let bs := packedMask H
    let qs := denseRows read
    graftTree bs u (stretchRows qs) = [] ↔ limbCount u bs qs ≤ 1 := by
  intro bs qs
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  let Q := (indexedPack vs get u (enumerate vs H)).1.1
  let ps := (enumerate vs Q).product (enumerate vs Q)
  have len : (packedMask H).length = n := by simp [packedMask]
  have init : List.range n = graftRows (n := n) id := by rw [← List.map_coe_finRange]; rfl
  have eq (p : Fin n × Fin n) : p ∈ sortedPairs vs get Q ↔ p.1 ∈ Q ∧ p.2 ∈ Q := by
    let f := fun t : (Fin n × Fin n) × (Fin n × Fin n) => (edgeProbe get t.1 t.2).2
    have upper (a) : f a ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ a)
    have cap (a b) : (edgeProbe get a b).2 ≤ Finset.univ.sup f := upper (a,b)
    change p ∈ (meterSort (edgeProbe get) ps.length ps).1.1 ↔ _
    rw [(meterSort_spec (edgeProbe get) _ cap ps.length ps).1,(sortCount_spec _ _ ps le_rfl).1,
      List.mem_mergeSort]
    obtain ⟨i,j⟩ := p
    simp [ps,List.mem_product,enumerate,vs]
  unfold bs qs
  rw [graftTree,len,rank_tree,init,graft_diag,limb_count,Finset.card_le_one]
  change (∀ p ∈ sortedPairs vs get Q, p.1 = p.2) ↔ ∀ a ∈ Q, ∀ b ∈ Q, a = b
  exact ⟨fun h a ha b hb => h (a,b) ((eq _).mpr ⟨ha,hb⟩),
    fun h p hp => h _ ((eq p).mp hp).1 _ ((eq p).mp hp).2⟩

#print axioms graft_read
#print axioms graft_map
#print axioms graft_step
#print axioms graft_insert
#print axioms graft_scan
#print axioms graft_tree
#print axioms graft_sublist
#print axioms graft_bound
#print axioms graft_keep
#print axioms graft_diag
#print axioms graft_live
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
