import CorrelationClustering.AstraDeviceRootReply
import CorrelationClustering.AstraDeviceSprigNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem frond_product {α β : Type} [DecidableEq α] [DecidableEq β]
    (hs : List α) (xs : List β) (clean : xs.Nodup) :
    (hs ×ˢ xs).dedup = hs.dedup ×ˢ xs := by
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
      have nd : (xs.map (Prod.mk h)).Nodup := clean.map (by intro a b e; exact (Prod.mk.inj e).2)
      rw [dis.dedup_append,nd.dedup,ih,List.dedup_cons_of_notMem hm,List.product_cons]

def frondKeys (n : ℕ) :=
  let vs := List.finRange n
  vs ×ˢ (vs ×ˢ (vs ×ˢ vs))

theorem frond_blocks (n r : ℕ) :
    let vs := List.finRange n
    (boxCols vs r).map Subtype.val = (words vs r).dedup.product (frondKeys n) := by
  intro vs
  have nd : vs.Nodup := List.nodup_finRange n
  rw [offset_map,offset_block]
  exact frond_product _ _ (nd.product (nd.product (nd.product nd)))

theorem frond_key (y x : Fin n) :
    (frondKeys n)[squareIndex n y.val x.val]? = some (y,x,y,x) := by
  have h (z : Fin n) : (List.finRange n)[z.val]? = some z := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  have e := offset_product (h y) (offset_product (h x) (offset_product (h y) (h x)))
  simp only [List.length_product,List.length_finRange] at e
  exact e

def frondRank (r : ℕ) (h : History (Fin n)) :=
  @List.idxOf _ instBEqOfDecidableEq h (words (List.finRange n) r).dedup

def frondIndex (n j y x : ℕ) := j*(n*(n*(n*n))) + squareIndex n y x

theorem frond_index (r : ℕ) (h : History (Fin n)) (short : h.length ≤ r) (y x : Fin n) :
    UnitBox.colAddress (List.finRange n) r (h,y,x,y,x) =
      frondIndex n (frondRank r h) y.val x.val := by
  let vs := List.finRange n
  let hs := (words vs r).dedup
  let c : Col (Fin n) := (h,y,x,y,x)
  let j := frondIndex n (frondRank r h) y.val x.val
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have ok : c ∈ (columns vs r).toFinset := List.mem_toFinset.mpr ((columns_spec all r c).mpr short)
  have he : h ∈ hs := List.mem_dedup.mpr ((words_spec all r h).mpr short)
  have hh : hs[frondRank r h]? = some h := by
    have le : frondRank r h < hs.length := List.idxOf_lt_length_iff.mpr he
    rw [List.getElem?_eq_getElem (by exact le)]
    exact congrArg some (List.getElem_idxOf (a := h) (l := hs) le)
  have g : ((boxCols vs r).map Subtype.val)[j]? = some c := by
    have e := offset_product hh (frond_key y x)
    have len : (frondKeys n).length = n*(n*(n*n)) := by
      unfold frondKeys
      simp only [List.length_product,List.length_finRange]
    rw [len] at e
    rw [frond_blocks]
    exact e
  obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp g
  rw [List.length_map] at b
  rw [List.getElem_map] at hb
  have eq : (boxCols vs r)[j] = (⟨c,ok⟩ : Face.Vars vs r) := Subtype.ext hb
  change UnitBox.colAddress vs r c = j
  rw [UnitBox.colAddress,dif_pos ok,← eq]
  exact List.idxOf_getElem (List.nodup_dedup _) _ _

def frondPlan (m j : ℕ) :=
  ((List.range m).product (List.range m)).map fun p => frondIndex m j p.1 p.2 + 2

theorem frond_plan (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (h : History (Fin n)) (short : h.length ≤ r) :
    (frondPlan n (frondRank r h)).map (slotValue x) =
      (sprigPairs n).map (sprigValue (slotQuery r x fee) h) := by
  rw [frondPlan,← List.map_coe_finRange,← rank_pairs,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p _
  change slotValue x (frondIndex n (frondRank r h) p.1.val p.2.val + 2) = _
  rw [← frond_index r h short,slot_shift]
  exact congrFun (UnitBox.point_address r x) (h,p.1,p.2,p.1,p.2)

def frondSlots (n r : ℕ) (p : ℕ × ℕ) :=
  if h : p.1 < n ∧ p.2 < n then
    frondPlan n (frondRank r [s((⟨p.1,h.1⟩ : Fin n),⟨p.2,h.2⟩)])
  else []

theorem frond_read (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (p : ℕ × ℕ) :
    (frondSlots n r p).map (slotValue x) = sprigRead (slotQuery r x fee) p := by
  unfold frondSlots sprigRead
  split
  · exact frond_plan r x fee _ hr
  · rfl

def frondJob (n r k Z B : ℕ) (bs : Tape) (point : List ℚ) :=
  let get := fun j => ((0:ℚ)::1::point)[j]?.getD 0
  let xs := (UnitBox.rootPlan n).map get
  let es := sprigEdges bs (128*Z) xs
  sprigRecord k Z B bs xs (es.map fun p => (frondSlots n r p).map get)

theorem frond_node (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    ∃ H : Finset (Fin n), frondJob n r a.k Z (min B n) (packedMask H) (List.ofFn x) =
      (UnitBox.wireSplit a.v).2 := by
  intro a
  obtain ⟨H,h⟩ := sprig_node (slotQuery r x fee) S B r K Z
  refine ⟨H,?_⟩
  let get := slotValue x
  have he : (fun p => (frondSlots n r p).map get) = sprigRead (slotQuery r x fee) :=
    funext (frond_read r x fee hr)
  unfold frondJob
  change sprigRecord _ _ _ _ ((UnitBox.rootPlan n).map get)
    ((sprigEdges _ _ ((UnitBox.rootPlan n).map get)).map (fun p => (frondSlots n r p).map get)) = _
  rw [he,show (UnitBox.rootPlan n).map get = _ from root_cells r x fee]
  exact h

theorem frond_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ H : Finset (Fin n), frondJob n r a.k Z B (packedMask H) (List.ofFn x) =
          (UnitBox.wireSplit a.v).2 := by
  intro vs
  rcases root_reply G r t out run with h | ⟨B,hB,x,eq,hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,fun fee => ⟨hw fee,?_⟩⟩
    intro S K Z
    simpa only [min_eq_left hB] using frond_node r x fee hr S B K Z

#print axioms frond_product
#print axioms frond_blocks
#print axioms frond_key
#print axioms frond_index
#print axioms frond_plan
#print axioms frond_read
#print axioms frond_node
#print axioms frond_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
