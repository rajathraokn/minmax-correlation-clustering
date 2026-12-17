import CorrelationClustering.AstraDeviceFrondRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem fern_product {α β : Type} [DecidableEq α] [DecidableEq β]
    (hs : List α) (xs : List β) :
    (hs ×ˢ xs).dedup = hs.dedup ×ˢ xs.dedup := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.product_cons]
    by_cases hm : h ∈ hs
    · have sub : xs.map (Prod.mk h) ⊆ (hs ×ˢ xs) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact List.mem_product.mpr ⟨hm,hy⟩
      rw [sub.dedup_append_right,ih,List.dedup_cons_of_mem hm]
    · have dis : List.Disjoint (xs.map (Prod.mk h)) ((hs ×ˢ xs)) := by
        intro x hx ht
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        exact hm (List.mem_product.mp ht).1
      have inj : Function.Injective (Prod.mk h : β → α × β) := fun _ _ e => (Prod.mk.inj e).2
      rw [dis.dedup_append,List.dedup_map_of_injective inj,ih,List.dedup_cons_of_notMem hm,List.product_cons]

def fernHeads (n : ℕ) := (sprigPairs n).map boughPair

def fernCons (p : Sym2 (Fin n) × History (Fin n)) := p.1 :: p.2

theorem fern_words (n r : ℕ) :
    let vs := List.finRange n
    (words vs (r+1)).dedup =
      [] :: (((fernHeads n).dedup ×ˢ (words vs r).dedup).map fernCons) := by
  intro vs
  have eq : words vs (r+1) = [] :: (((fernHeads n) ×ˢ (words vs r)).map fernCons) := by
    change words vs (r+1) = [] :: (((fernHeads n).product (words vs r)).map fernCons)
    simp only [words,fernHeads,sprigPairs,List.product,List.map_flatMap,List.flatMap_map,
      List.map_map,List.flatMap_assoc,Function.comp_def,fernCons,boughPair,vs]
  have inj : Function.Injective (fernCons (n := n)) := by
    intro x y he
    exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
  rw [eq,List.dedup_cons_of_notMem,List.dedup_map_of_injective inj,fern_product]
  simp [fernCons]

def fernPairs (n : ℕ) :=
  (((List.range n).product (List.range n)).map fun p => s(p.1,p.2)).dedup

theorem fern_pairs (n : ℕ) :
    (fernHeads n).dedup.map (Sym2.map Fin.val) = fernPairs n := by
  rw [← List.dedup_map_of_injective (Sym2.map.injective Fin.val_injective)]
  unfold fernPairs fernHeads sprigPairs
  rw [← List.map_coe_finRange,← rank_pairs,List.map_map,List.map_map]
  rfl

def fernWidth (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => 1 + (fernPairs n).length * fernWidth n r

theorem fern_width (n r : ℕ) :
    (words (List.finRange n) r).dedup.length = fernWidth n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fern_words,List.length_cons,List.length_map,List.length_product,ih,fernWidth,
      ← fern_pairs,List.length_map,Nat.add_comm]

def fernId (n : ℕ) (p : ℕ × ℕ) :=
  @List.idxOf _ instBEqOfDecidableEq s(p.1,p.2) (fernPairs n)

theorem fern_head (i j : Fin n) :
    (fernHeads n).dedup[fernId n (i.val,j.val)]? = some s(i,j) := by
  have hm : s(i.val,j.val) ∈ fernPairs n := by
    refine List.mem_dedup.mpr (List.mem_map.mpr ⟨(i.val,j.val),?_,rfl⟩)
    exact List.mem_product.mpr ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩
  have h : (fernPairs n)[fernId n (i.val,j.val)]? = some s(i.val,j.val) :=
    List.getElem?_idxOf hm
  rw [← fern_pairs,List.getElem?_map] at h
  obtain ⟨p,hp,e⟩ := Option.map_eq_some_iff.mp h
  have he : p = s(i,j) := Sym2.map.injective Fin.val_injective e
  exact he ▸ hp

def fernRank (n r : ℕ) (p : ℕ × ℕ) :=
  fernId n p * fernWidth n (r-1) + 1

theorem fern_rank (r : ℕ) (hr : 0 < r) (i j : Fin n) :
    frondRank r [s(i,j)] = fernRank n r (i.val,j.val) := by
  cases r with
  | zero => omega
  | succ r =>
    let vs := List.finRange n
    let hs := (words vs (r+1)).dedup
    let k := fernRank n (r+1) (i.val,j.val)
    have nil : (words vs r).dedup[0]? = some [] := by
      obtain ⟨ts,h,ne⟩ := offset_empty (List.finRange n) r
      unfold vs
      rw [h,List.dedup_cons_of_notMem ne]
      rfl
    have e := offset_product (fern_head i j) nil
    unfold vs at e
    rw [fern_width,Nat.add_zero] at e
    have g : hs[k]? = some [s(i,j)] := by
      unfold hs vs k fernRank
      rw [fern_words,Nat.add_sub_cancel,List.getElem?_cons_succ,List.getElem?_map,e]
      rfl
    obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp g
    change @List.idxOf _ instBEqOfDecidableEq [s(i,j)] hs = k
    rw [← hb]
    exact List.idxOf_getElem (List.nodup_dedup _) _ _

def fernSlots (n r : ℕ) (p : ℕ × ℕ) :=
  if p.1 < n ∧ p.2 < n then frondPlan n (fernRank n r p) else []

theorem fern_slots (n r : ℕ) (hr : 0 < r) (p : ℕ × ℕ) :
    fernSlots n r p = frondSlots n r p := by
  unfold fernSlots frondSlots
  split
  next h => rw [fern_rank r hr]
  · rfl

theorem fern_dimension (n r : ℕ) :
    (boxCols (List.finRange n) r).length = fernWidth n r * (n*(n*(n*n))) := by
  have e := congrArg List.length (frond_blocks n r)
  rw [← List.length_map (f := Subtype.val),frond_blocks]
  refine (List.length_product _ _).trans ?_
  simp only [fern_width,frondKeys,List.length_product,List.length_finRange]

theorem fern_bound (n r : ℕ) (hr : 0 < r) (p : ℕ × ℕ) (j : ℕ) (hj : j ∈ fernSlots n r p) :
    2 ≤ j ∧ j < (boxCols (List.finRange n) r).length + 2 := by
  rw [fern_slots n r hr,frondSlots] at hj
  split at hj
  next hp =>
    let h : History (Fin n) := [s(⟨p.1,hp.1⟩,⟨p.2,hp.2⟩)]
    change j ∈ frondPlan n (frondRank r h) at hj
    rw [frondPlan,← List.map_coe_finRange,← rank_pairs,List.map_map] at hj
    obtain ⟨⟨y,x⟩,_,rfl⟩ := List.mem_map.mp hj
    refine ⟨Nat.le_add_left _ _,Nat.add_lt_add_right ?_ _⟩
    change frondIndex n (frondRank r h) y.val x.val < _
    rw [← frond_index r h hr]
    have ok : (h,y,x,y,x) ∈ (columns (List.finRange n) r).toFinset :=
      List.mem_toFinset.mpr ((columns_spec (fun i => List.mem_finRange i) r _).mpr hr)
    rw [UnitBox.colAddress,dif_pos ok]
    exact List.idxOf_lt_length_iff.mpr (box_cols_all _ _ _)
  · contradiction

def fernStride (n d : ℕ) := (d / (n*(n*(n*n))) - 1) / (fernPairs n).length

theorem fern_stride (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    fernStride n (boxCols (List.finRange n) r).length = fernWidth n (r-1) := by
  have hp : 0 < (fernPairs n).length := by
    have mem : s(0,0) ∈ fernPairs n := by
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(0,0),List.mem_product.mpr
        ⟨List.mem_range.mpr hn,List.mem_range.mpr hn⟩,rfl⟩)
    exact List.length_pos_of_mem mem
  cases r with
  | zero => omega
  | succ r =>
    rw [fernStride,fern_dimension,Nat.mul_div_cancel _ (by positivity),fernWidth,
      Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hp,Nat.add_sub_cancel]

def fernDirect (n d : ℕ) (p : ℕ × ℕ) :=
  if p.1 < n ∧ p.2 < n then frondPlan n (fernId n p * fernStride n d + 1) else []

theorem fern_direct (n r : ℕ) (hr : 0 < r) (p : ℕ × ℕ) :
    fernDirect n (boxCols (List.finRange n) r).length p = fernSlots n r p := by
  unfold fernDirect fernSlots
  split
  next h => rw [fern_stride n r (lt_of_le_of_lt (Nat.zero_le _) h.1) hr,fernRank]
  · rfl

def fernJob (n k Z B : ℕ) (bs : Tape) (point : List ℚ) :=
  let get := fun j => ((0:ℚ)::1::point)[j]?.getD 0
  let xs := (UnitBox.rootPlan n).map get
  let es := sprigEdges bs (128*Z) xs
  sprigRecord k Z B bs xs (es.map fun p => (fernDirect n point.length p).map get)

theorem fern_job (n r k Z B : ℕ) (hr : 0 < r) (bs : Tape) (point : List ℚ)
    (len : point.length = (boxCols (List.finRange n) r).length) :
    fernJob n k Z B bs point = frondJob n r k Z B bs point := by
  simp only [fernJob,frondJob,len,fern_direct n r hr,fern_slots n r hr]

theorem fern_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ H : Finset (Fin n), fernJob n a.k Z B (packedMask H) (List.ofFn x) =
          (UnitBox.wireSplit a.v).2 := by
  intro vs
  rcases frond_root G r hr t out run with h | ⟨B,hB,x,eq,reply⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,fun fee => ⟨(reply fee).1,?_⟩⟩
    intro S K Z a
    obtain ⟨H,h⟩ := (reply fee).2 S K Z
    exact ⟨H,(fern_job n r a.k Z B hr _ _ List.length_ofFn).trans h⟩

#print axioms fern_product
#print axioms fern_words
#print axioms fern_pairs
#print axioms fern_width
#print axioms fern_head
#print axioms fern_rank
#print axioms fern_slots
#print axioms fern_dimension
#print axioms fern_bound
#print axioms fern_stride
#print axioms fern_direct
#print axioms fern_job
#print axioms fern_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
