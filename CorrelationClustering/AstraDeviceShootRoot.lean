import CorrelationClustering.AstraDeviceCanopyRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shoot_get (r : ℕ) (h : History (Fin n)) (le : h.length ≤ r) :
    (words (List.finRange n) r).dedup[frondRank r h]? = some h := by
  have he := List.mem_dedup.mpr ((words_spec (fun i => List.mem_finRange i) r h).mpr le)
  exact List.getElem?_idxOf he

theorem shoot_cons (r : ℕ) (h : History (Fin n)) (le : h.length ≤ r) (a b : Fin n) :
    frondRank (r+1) (s(a,b)::h) =
      fernId n (a.val,b.val)*fernWidth n r + frondRank r h + 1 := by
  have e := offset_product (fern_head a b) (shoot_get r h le)
  rw [fern_width] at e
  have g : (words (List.finRange n) (r+1)).dedup[fernId n (a.val,b.val)*fernWidth n r + frondRank r h + 1]? = some (s(a,b)::h) := by
    rw [fern_words,List.getElem?_cons_succ,List.getElem?_map,e]
    rfl
  obtain ⟨bnd,hb⟩ := List.getElem?_eq_some_iff.mp g
  rw [frondRank,← hb]
  exact List.idxOf_getElem (List.nodup_dedup _) _ _

def shootStride (n r d : ℕ) := if d < r then fernWidth n (r-d-1) else 0

theorem shoot_rank (r : ℕ) (h : History (Fin n)) (le : h.length < r) (p : Fin n × Fin n) :
    frondRank r (h ++ [boughPair p]) =
      frondRank r h + (vineId (rankEdge p) * shootStride n r h.length + 1) := by
  induction h generalizing r with
  | nil =>
    have zero : frondRank r ([] : History (Fin n)) = 0 := by
      obtain ⟨ts,e,ne⟩ := offset_empty (List.finRange n) r
      rw [frondRank,e,List.dedup_cons_of_notMem ne]
      simp
    rw [zero,zero_add,List.nil_append,show boughPair p = s(p.1,p.2) from rfl,
      fern_rank r le,fernRank,vine_id n _ ⟨p.1.isLt,p.2.isLt⟩,shootStride,if_pos le]
    rfl
  | cons q h ih =>
    cases r with
    | zero => omega
    | succ r =>
      induction q using Sym2.ind with
      | h a b =>
        rw [List.length_cons] at le
        rw [List.cons_append,shoot_cons r _ (by rw [List.length_append]; simp; omega),
          shoot_cons r h (by omega),ih r (by omega),List.length_cons]
        have eq : shootStride n (r+1) (h.length+1) = shootStride n r h.length := by
          simp [shootStride]
        rw [eq]
        omega

def shootPlan (n : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | r+1 => let tail := shootPlan n r
           tail.length :: (List.range (vineSize n)).flatMap (fun _ => tail)

theorem shoot_plan (n r : ℕ) :
    (words (List.finRange n) r).dedup.map (fun h => shootStride n r h.length) =
      shootPlan n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have l := congrArg List.length ih
    rw [List.length_map,fern_width] at l
    have e : (fernHeads n).dedup.length = vineSize n := by
      rw [← List.length_map (f := Sym2.map Fin.val),fern_pairs,vine_pairs,vine_length]
    have step (p : Sym2 (Fin n)) : (fun h : History (Fin n) =>
        shootStride n (r+1) (fernCons (p,h)).length) =
        (fun h => shootStride n r h.length) := by
      funext h
      simp [fernCons,shootStride]
    rw [fern_words,shootPlan,List.map_cons,List.map_map]
    have tail (p : Sym2 (Fin n)) :
        (words (List.finRange n) r).dedup.map (fun h => shootStride n (r+1) (fernCons (p,h)).length) =
          shootPlan n r := by rw [step,ih]
    rw [show ((fernHeads n).dedup ×ˢ (words (List.finRange n) r).dedup) =
        (fernHeads n).dedup.flatMap (fun x => (words (List.finRange n) r).dedup.map (Prod.mk x)) from rfl]
    simp only [List.map_flatMap,List.map_map,Function.comp_def,tail]
    simp [shootStride,l,List.flatMap_def,List.map_const',e]

def shootSpan (n : ℕ) := n*(n*(n*n))

def shootTags (n r : ℕ) := (shootPlan n r).flatMap (List.replicate (shootSpan n))

theorem shoot_tags (n r : ℕ) :
    (boxCols (List.finRange n) r).map (fun c => shootStride n r c.1.1.length) = shootTags n r := by
  let f : Col (Fin n) → ℕ := fun c => shootStride n r c.1.length
  have e := congrArg (List.map f) (frond_blocks n r)
  have l : (frondKeys n).length = shootSpan n := by unfold frondKeys shootSpan; simp only [List.length_product,List.length_finRange]
  simp only [List.map_map,Function.comp_def,List.product,List.map_flatMap,f,List.map_const',l] at e
  rw [shootTags,← shoot_plan,List.flatMap_map]
  exact e

theorem shoot_product {α β : Type} {xs : List α} {ys : List β} {i k d : ℕ}
    {a a' : α} {b : β} (nd : (xs ×ˢ ys).Nodup)
    (old : (xs ×ˢ ys)[i]? = some (a,b)) (ha : xs[k]? = some a) (step : xs[k+d]? = some a') :
    (xs ×ˢ ys)[i+d*ys.length]? = some (a',b) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_product.mp (List.mem_of_getElem? old)).2
  obtain ⟨_,u⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨_,v⟩ := List.getElem?_eq_some_iff.mp (offset_product ha hj)
  rw [nd.getElem_inj_iff.mp (u.trans v.symm),show k*ys.length+j+d*ys.length =
    (k+d)*ys.length+j by ring]
  exact offset_product step hj

theorem shoot_move (r : ℕ) (i : Fin (boxCols (List.finRange n) r).length) (p : Fin n × Fin n) :
    let cs := boxCols (List.finRange n) r
    let c := (cs.get i).1
    c.1.length < r →
    (cs.map Subtype.val)[i.val + (vineId (rankEdge p)*shootStride n r c.1.length + 1)*shootSpan n]? =
      some (c.1 ++ [boughPair p],c.2) := by
  intro cs c le
  have old : (cs.map Subtype.val)[i.val]? = some (c.1,c.2) := by
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  have nd : (cs.map Subtype.val).Nodup :=
    List.Nodup.map Subtype.val_injective (List.nodup_dedup _)
  have e := shoot_get r (c.1 ++ [boughPair p]) (by simp; omega)
  rw [shoot_rank r c.1 le p] at e
  have l : (frondKeys n).length = shootSpan n := by
    unfold frondKeys shootSpan
    simp only [List.length_product,List.length_finRange]
  unfold cs at old nd ⊢
  rw [frond_blocks] at old nd ⊢
  rw [← l]
  exact shoot_product nd old (shoot_get r c.1 le.le) e

def shootRead (n i stride : ℕ) (point : List ℚ) (p : ℕ × ℕ) :=
  if stride = 0 then (0 : ℚ) else petalAt point (i + (vineId p*stride+1)*shootSpan n)

theorem shoot_read (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w)
    (i : Fin (boxCols (List.finRange n) r).length) (p : Fin n × Fin n) :
    let c := ((boxCols (List.finRange n) r).get i).1
    shootRead n i.val ((shootTags n r)[i.val]?.getD 0) (List.ofFn (canopyChart r w)) (rankEdge p) =
      (w (c.1 ++ [boughPair p],c.2)).1 := by
  intro c
  have ht : (shootTags n r)[i.val]?.getD 0 = shootStride n r c.1.length := by
    rw [← shoot_tags,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [ht,shootRead]
  by_cases le : c.1.length < r
  · have ne : shootStride n r c.1.length ≠ 0 := by
      rw [shootStride,if_pos le]
      cases r-c.1.length-1 <;> simp [fernWidth]
    have tab : List.ofFn (canopyChart r w) =
        ((boxCols (List.finRange n) r).map Subtype.val).map (fun c => (w c).1) := by
      apply List.ext_getElem
      · simp
      · intro j _ _
        simp [canopyChart]
    rw [if_neg ne,petalAt,tab,List.getElem?_map,shoot_move r i p le]
    rfl
  · rw [shootStride,if_neg le,if_pos rfl]
    exact ((hw _).2 (by simp; omega)).symm

def shootBase (n : ℕ) (point : List ℚ) :=
  (UnitBox.rootPlan n).map (petalAt ((0:ℚ)::1::point))

theorem shoot_base (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w) :
    shootBase n (List.ofFn (canopyChart r w)) = denseRows w := by
  have h := root_cells r (canopyChart r w) (fun c => (w c).2)
  rw [canopy_chart r b w hw] at h
  exact h

def shootPart (n i stride : ℕ) (point xs : List ℚ) (p : ℕ × ℕ) :=
  shootRead n i stride point p / sprigWeight n xs p

theorem shoot_fold (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w)
    (i : Fin (boxCols (List.finRange n) r).length) (ps : List (Fin n × Fin n)) :
    let c := ((boxCols (List.finRange n) r).get i).1
    let get := (meterMatrix (List.finRange n) w).1
    let term := shootPart n i.val ((shootTags n r)[i.val]?.getD 0)
      (List.ofFn (canopyChart r w)) (denseRows w)
    ((ps.map rankEdge).map term).sum =
      (Mix.fold (fun a b => (get a b).1) (fun p => w (c.1 ++ [p],c.2)) (ps.map boughPair)).1 := by
  intro c get term
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,Mix.fold]
    simp only [term,shootPart,shoot_read r b w hw,sprig_weight,field_eq,Bool.false_eq_true,
      if_false,if_true]
    rfl

def shootUpdate (n r K : ℕ) (point xs : List ℚ) (es : List (ℕ × ℕ)) :=
  (List.range point.length).map fun i =>
    (petalAt point i + (es.map (shootPart n i ((shootTags n r)[i]?.getD 0) point xs)).sum) / (K : ℚ)

theorem shoot_update (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w)
    (ps : List (Fin n × Fin n)) (K : ℕ) :
    let get := (meterMatrix (List.finRange n) w).1
    shootUpdate n r K (List.ofFn (canopyChart r w)) (denseRows w) (ps.map rankEdge) =
      List.ofFn (canopyChart r (Mix.query w (fun a b => (get a b).1) (ps.map boughPair) K)) := by
  intro get
  unfold shootUpdate
  apply List.ext_getElem
  · simp
  · intro j _ hj
    rw [List.length_ofFn] at hj
    have e := shoot_fold r b w hw ⟨j,hj⟩ ps
    rw [List.getElem_map,List.getElem_range,e,petalAt,List.getElem?_eq_getElem
      (by rw [List.length_ofFn]; exact hj),List.getElem_ofFn,List.getElem_ofFn]
    simp only [canopyChart,Mix.query,field_eq,Bool.false_eq_true,if_false,if_true,Option.getD_some]
    rfl

def shootChild (r u K : ℕ) (bs : Tape) (point : List ℚ) :=
  let xs := shootBase bs.length point
  shootUpdate bs.length r K point xs (sprigEdges bs u xs)

theorem shoot_prepare (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w)
    (H : Finset (Fin n)) (u K : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    shootChild r u K (packedMask H) (List.ofFn (canopyChart r w)) =
      List.ofFn (canopyChart r (Mix.prepare vs w (fun a b => (get a b).1) F K).1) := by
  intro vs get Q F
  obtain ⟨ps,ha,hb,_⟩ := bough_query w H u K (fun a b => (get a b).1)
  have he : sprigEdges (packedMask H) u (denseRows w) = ps.map rankEdge := by
    unfold sprigEdges
    rw [show (packedMask H).length = n by simp [packedMask],ha]
  rw [shootChild,show (packedMask H).length = n by simp [packedMask]]
  simp only [shoot_base r b w hw,he,shoot_update r b w hw]
  rw [← hb]

theorem shoot_size (n r : ℕ) :
    (shootTags n r).length = (boxCols (List.finRange n) r).length ∧
    (boxCols (List.finRange n) r).length = fernWidth n r * shootSpan n := by
  constructor
  · rw [← shoot_tags,List.length_map]
  · have h := congrArg List.length (frond_blocks n r)
    have e : ((words (List.finRange n) r).dedup.product (frondKeys n)).length =
        (words (List.finRange n) r).dedup.length * (frondKeys n).length :=
      List.length_product _ _
    rw [List.length_map,e,fern_width] at h
    rw [h]
    unfold frondKeys shootSpan
    simp only [List.length_product,List.length_finRange]

theorem shoot_limit (n r : ℕ) (hn : 0 < n) :
    ∀ j ≤ r, (shootPlan n j).length ≤ (boxCols (List.finRange n) r).length ∧
      ∀ a ∈ shootPlan n j, a ≤ (boxCols (List.finRange n) r).length := by
  have vn : 0 < vineSize n := by
    unfold vineSize
    have e := Nat.mul_le_mul_right (n+1) hn
    omega
  have inc (j : ℕ) : (shootPlan n j).length ≤ (shootPlan n (j+1)).length := by
    rw [shootPlan]
    simp only [List.flatMap_def,List.map_const',List.length_range,List.length_cons,
      List.length_flatten,List.map_replicate,List.sum_replicate_nat]
    exact le_trans (Nat.le_mul_of_pos_left _ vn) (Nat.le_succ _)
  have bd (j : ℕ) (hj : j ≤ r) : (shootPlan n j).length ≤ (boxCols (List.finRange n) r).length := by
    refine le_trans (monotone_nat_of_le_succ inc hj) ?_
    rw [← shoot_plan,List.length_map,fern_width,(shoot_size n r).2]
    exact Nat.le_mul_of_pos_right _ (by unfold shootSpan; positivity)
  intro j hj
  refine ⟨bd j hj,?_⟩
  induction j with
  | zero => simp [shootPlan]
  | succ j ih =>
    rw [shootPlan]
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · rw [h]
      exact bd j (by omega)
    · obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp h
      exact ih (by omega) a hx

#print axioms shoot_get
#print axioms shoot_cons
#print axioms shoot_rank
#print axioms shoot_plan
#print axioms shoot_tags
#print axioms shoot_product
#print axioms shoot_move
#print axioms shoot_read
#print axioms shoot_base
#print axioms shoot_fold
#print axioms shoot_update
#print axioms shoot_prepare
#print axioms shoot_size
#print axioms shoot_limit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
