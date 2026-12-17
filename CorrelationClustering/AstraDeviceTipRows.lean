import CorrelationClustering.AstraDeviceStemThreshold

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem tip_mark (U : Finset (Fin n)) (p : Pass (Fin n)) (x : Fin n) :
    mark U (fun _ => id) p x = if x ∈ p.2 then some (p.1 x,x) else none := by
  simp [mark,retain]

def tipFree (tags : List (ℕ × Tape)) (x : ℕ) :=
  !(tags.any fun t => t.1 == x)

theorem tip_free (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (x : Fin n) :
    tipFree (twigTags U ps) x.val = true ↔ codes U (fun _ => id) ps x = blank ps := by
  rw [codes,blank,List.map_inj_left]
  simp [tipFree,twigTags,List.any_eq_true,← Bool.not_eq_true,enumerate,
    Fin.val_inj,tip_mark]

theorem tip_unique (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (x y : Fin n)
    (h : codes U (fun _ => id) ps x = codes U (fun _ => id) ps y) (ne : x ≠ y) :
    codes U (fun _ => id) ps x = blank ps := by
  rw [codes,codes,List.map_inj_left] at h
  rw [codes,blank,List.map_inj_left]
  intro p hp
  have e := h p hp
  simp only [tip_mark] at e ⊢
  split
  · split at e <;> simp_all
  · rfl

theorem tip_jobs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let vs := List.finRange n
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let ps := grid.2.map viewPass
    (runJobs vs grid.1.2 ps (fun _ => (id,1))).1 = codes grid.1.2 (fun _ => id) ps := by
  intro vs grid ps
  let f : Finset (Fin n) → Retained n := fun _ => (⟨⟨[],id⟩,Nat.zero_le _⟩,0)
  have e := (retainCache_spec (fun i => List.mem_finRange i) (List.nodup_finRange n)
    get S m u L k M (f := f) (g := fun _ => (id,1)) (fun _ => rfl)).1
  exact e.symm.trans (twig_cache get S m u L k M f)

def tipKey (l : ℕ) (tags : List (ℕ × Tape)) (x : ℕ) :=
  if 1 < l ∨ tipFree tags x ≠ true then some x else none

theorem tip_split (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (l : ℕ) :
    let vs := List.finRange n
    let f := if 1 < l then id else rep vs (fun _ => ())
    let key := splitKey (codes U (fun _ => id) ps) (blank ps) f
    let g := fun x : Fin n => tipKey l (twigTags U ps) x.val
    (labelTable vs key).1 = rep vs g := by
  intro vs f key g
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  rw [(labelTable_spec all key).1]
  have e (x y : Fin n) : key x = key y ↔ g x = g y := by
    by_cases ne : x = y
    · subst y; simp
    have d : x.val ≠ y.val := mt Fin.ext ne
    have eq : codes U (fun _ => id) ps x = codes U (fun _ => id) ps y ↔
        codes U (fun _ => id) ps x = blank ps ∧ codes U (fun _ => id) ps y = blank ps :=
      ⟨fun h => ⟨tip_unique U ps x y h ne,tip_unique U ps y x h.symm (Ne.symm ne)⟩,
       fun h => h.1.trans h.2.symm⟩
    have unit : rep vs (fun _ => ()) x = rep vs (fun _ => ()) y :=
      (rep_eq all _ x y).mpr rfl
    simp only [key,splitKey,g,tipKey,ne_eq,tip_free,Prod.mk.injEq,f,eq]
    by_cases b : 1 < l <;> by_cases i : codes U (fun _ => id) ps x = blank ps <;>
      by_cases j : codes U (fun _ => id) ps y = blank ps <;> simp [b,i,j,d,ne,unit]
  funext y
  unfold rep
  simp only [e]

def tipMask (bs : Tape) (tags : List (ℕ × Tape)) :=
  (List.range bs.length).map fun x => bs[x]?.getD false && tipFree tags x

theorem tip_mask (U : Finset (Fin n)) (ps : List (Pass (Fin n))) :
    tipMask (packedMask U) (twigTags U ps) =
      packedMask (U.filter fun x => codes U (fun _ => id) ps x = blank ps) := by
  have len : (packedMask U).length = n := by simp [packedMask]
  rw [tipMask,len,← List.map_coe_finRange,List.map_map]
  conv => rhs; unfold packedMask
  apply List.map_congr_left
  intro x _
  have bit : (packedMask U)[x.val]?.getD false = maskBit U x := by
    simp [packedMask,List.getElem?_map]
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,bit,Bool.and_eq_true,maskBit_iff,Finset.mem_filter,tip_free]

theorem tip_layer (read : Query (Fin n)) (S : Finset (Fin n)) (m u L k M : ℕ)
    (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ) (h : ∀ A qs tree, (next A qs tree).1 = id) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let U := grid.1.2
    let tags := twigTags U (grid.2.map viewPass)
    let l := limbCount u (tipMask (packedMask U) tags) (denseRows read)
    let g := rep vs (fun x : Fin n => tipKey l tags x.val)
    (indexedLayer vs get S m u L k M (fun _ => (id,1)) next fee).1.1 =
      (indexedJoin vs get S U u (sourceValue grid.1.1.val) g).1.1 := by
  intro vs get grid U tags l g
  let ps := grid.2.map viewPass
  let H := U.filter fun x => codes U (fun _ => id) ps x = blank ps
  let Q := (indexedPack vs get u (enumerate vs H)).1.1
  have count : l = Q.card := by
    unfold l tags
    rw [tip_mask]
    exact limb_count read H u
  have br : (indexedBranch vs get H Q next).1.1.1 =
      if 1 < Q.card then id else rep vs (fun _ => ()) := by
    rw [indexedBranch]
    split <;> simp only [h]
  have e := tip_jobs get S m u L k M
  simp only [indexedLayer,← sourceGrid_spec,viewWork,viewPass]
  rw [e]
  change (indexedJoin vs get S U u (sourceValue grid.1.1.val)
    (labelTable vs (splitKey (codes U (fun _ => id) ps) (blank ps)
      (indexedBranch vs get H Q next).1.1.1)).1).1.1 = _
  unfold g
  rw [count,br,tip_split]

theorem tip_child (read : Query (Fin n)) (S : Finset (Fin n)) (B k L : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let u := (scaleWord k L).1.1
    let R := (scaleWord k L).1.2.1
    let grid := (sourceGrid vs get S (count L L).1 u R k (thresholdWord B L 0).1).1.1.1
    let U := grid.1.2
    let tags := twigTags U (grid.2.map viewPass)
    let l := limbCount u (tipMask (packedMask U) tags) (denseRows read)
    let g := rep vs (fun x : Fin n => tipKey l tags x.val)
    (Mix.execute vs B k 1 S L L read).1 =
      joinParts vs (readMatrix vs read).1 S U (1/u) (sourceValue grid.1.1.val) g := by
  intro vs get u R grid U tags l g
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have nd := List.nodup_finRange n
  have b : 4*u ≤ 32768*L := by simp only [u,scaleWord_eq]; omega
  have join := (indexedJoin_spec all nd read S U 0 k L u (sourceValue grid.1.1.val) g b).1
  rw [← indexedExecute_eq all nd B k 1 S L L read (Nat.le_add_left _ _)]
  simp only [indexedExecute]
  rw [tip_layer read S _ _ _ _ _ _ _ (by intros; rfl)]
  change (indexedJoin vs get S U u (sourceValue grid.1.1.val) g).1.1 = _
  unfold get
  rw [join,join_eq,(joinTable_spec all _ _ _ _ _ _).1]

def tipTags (k Z R M : ℕ) (us : Tape) (xs : List ℚ) :=
  let ts := peripheryMask us (256*(128*Z)) M xs
  (twigRounds k R us xs k (ts,[])).2

theorem tip_tags (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z R M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 R k M).1.1.1
    let U := grid.1.2
    tipTags k Z R (min M n) (packedMask U) (stretchRows (denseRows read)) =
      twigTags U (grid.2.map viewPass) := by
  intro vs get grid U
  have len : (packedMask U).length = n := by simp [packedMask]
  have e := sprout_clip (packedMask U) (256*(128*Z)) M (stretchRows (denseRows read))
  rw [len] at e
  have u : 128*Z = (scaleWord k Z).1.1 := by simp [scaleWord_eq]
  rw [tipTags,e,periphery_mask,u,twig_cover,List.nil_append]
  rfl

def tipChoice (k K Z : ℕ) (bs : Tape) (xs : List ℚ) (x : ℕ) :=
  localChoice bs.length x ((localTick k K Z bs xs : ℚ)/(128*Z : ℕ)) xs (orderedIds k K Z bs xs)

theorem tip_choice (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z R M : ℕ) (x : Fin n) :
    let get := (meterMatrix (List.finRange n) read).1
    let grid := (sourceGrid (List.finRange n) get S (count K Z).1 (scaleWord k Z).1.1 R k M).1.1.1
    tipChoice k K Z (packedMask S) (stretchRows (denseRows read)) x.val =
      (sourceValue grid.1.1.val x).map Fin.val := by
  intro get grid
  have len : (packedMask S).length = n := by simp [packedMask]
  obtain ⟨eq,ids⟩ := choice_score read S k K Z
  have u : 128*Z = (scaleWord k Z).1.1 := by simp [scaleWord_eq]
  rw [tipChoice,len,eq,ids,u,choice_first]
  simp only [grid,sourceGrid,sourcePartition,sourceLabels,sourceTab,sourceValue]
  rw [fetch_map _ _ _ _ (List.mem_finRange x)]
  rfl

def tipTouch (bs us : Tape) (u : ℕ) (xs : List ℚ) (g : ℕ → Option ℕ) (x : ℕ) :=
  (flagPoints us).any fun a => decide (g a = g x) && (flagPoints bs).any fun b =>
    !(us[b]?.getD false) && decide (xs[squareIndex us.length b a]?.getD 0 < 1/(u : ℚ)/4)

theorem tip_touch (read : Query (Fin n)) (S U : Finset (Fin n)) (u : ℕ)
    (g : ℕ → Option ℕ) (x : Fin n) :
    let vs := List.finRange n
    let f := rep vs (fun v : Fin n => g v.val)
    tipTouch (packedMask S) (packedMask U) u (stretchRows (denseRows read)) g x.val = true ↔
      ∃ a ∈ U, f a = f x ∧ ∃ b ∈ S, b ∉ U ∧ (readMatrix vs read).1 b a < 1/(u : ℚ)/4 := by
  intro vs f
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have len : (packedMask U).length = n := by simp [packedMask]
  have bit (b : Fin n) : (packedMask U)[b.val]?.getD false = maskBit U b := by
    simp [packedMask,List.getElem?_map]
  rw [tipTouch,flag_points,flag_points,len,← (meterMatrix_spec vs read).1]
  simp only [distancePoints,enumerate,List.any_map,List.any_eq_true,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq,Bool.and_eq_true,Function.comp_def,bit,
    Bool.not_eq_true',← Bool.not_eq_true,maskBit_iff,choice_distance,f,rep_eq all,vs]

def tipAttach (bs us : Tape) (u : ℕ) (xs : List ℚ) (p g : ℕ → Option ℕ) (x : ℕ) :
    Option ℕ ⊕ Option ℕ :=
  if us[x]?.getD false && !tipTouch bs us u xs g x then .inr (g x) else .inl (p x)

theorem tip_join (read : Query (Fin n)) (S U : Finset (Fin n)) (u : ℕ)
    (p g : ℕ → Option ℕ) (q : Fin n → Option (Fin n))
    (h : ∀ x : Fin n, p x.val = (q x).map Fin.val) :
    let vs := List.finRange n
    let f := rep vs (fun v : Fin n => g v.val)
    let key := tipAttach (packedMask S) (packedMask U) u (stretchRows (denseRows read)) p g
    (List.range n).map (rep (List.range n) key) =
      vs.map fun v => (joinParts vs (readMatrix vs read).1 S U (1/u) q f v).val := by
  intro vs f key
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  let touch := fun l => ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ (readMatrix vs read).1 b a < 1/(u : ℚ)/4
  let z := attach U q f touch
  have eq (x y : Fin n) : key x.val = key y.val ↔ z x = z y := by
    have bit (i : Fin n) : (packedMask U)[i.val]?.getD false = maskBit U i := by
      simp [packedMask,List.getElem?_map]
    have t (i : Fin n) : tipTouch (packedMask S) (packedMask U) u
        (stretchRows (denseRows read)) g i.val = true ↔ touch (f i) := tip_touch read S U u g i
    have e : f x = f y ↔ g x.val = g y.val := rep_eq all _ x y
    simp only [key,tipAttach,z,attach,bit,Bool.and_eq_true,maskBit_iff,Bool.not_eq_true',
      ← Bool.not_eq_true,t,h]
    split <;> split <;> simp [e,(Option.map_injective Fin.val_injective).eq_iff]
  rw [← List.map_coe_finRange,List.map_map]
  apply List.map_congr_left
  intro x _
  change rep ((List.finRange n).map Fin.val) key x.val = (rep vs z x).val
  simp only [rep,List.find?_map,Function.comp_def,eq,vs]
  cases (List.finRange n).find? (fun y => decide (z y = z x)) <;> rfl

def tipLabels (k L B : ℕ) (qs : List ℚ) (bs : Tape) :=
  let xs := stretchRows qs
  let us := localRemain k L L bs xs
  let tags := tipTags k L (lightZ k L) B us xs
  let l := limbCount (128*L) (tipMask us tags) qs
  let key := tipAttach bs us (128*L) xs (tipChoice k L L bs xs) (tipKey l tags)
  (List.range bs.length).map (rep (List.range bs.length) key)

theorem tip_labels (read : Query (Fin n)) (S : Finset (Fin n)) (B k L : ℕ) :
    tipLabels k L (min B n) (denseRows read) (packedMask S) =
      (List.finRange n).map fun v => ((Mix.execute (List.finRange n) B k 1 S L L read).1 v).val := by
  let vs := List.finRange n
  let u := (scaleWord k L).1.1
  let R := (scaleWord k L).1.2.1
  let M := (thresholdWord B L 0).1
  let grid := (sourceGrid vs (meterMatrix vs read).1 S (count L L).1 u R k M).1.1.1
  let tags := twigTags grid.1.2 (grid.2.map viewPass)
  let l := limbCount u (tipMask (packedMask grid.1.2) tags) (denseRows read)
  have size : (packedMask S).length = n := by simp [packedMask]
  have e : B = M := by simp [M,thresholdWord_eq,threshold,pow_two,Nat.sqrt_eq]
  have a : 128*L = u := by simp [u,scaleWord_eq]
  have b : lightZ k L = R := by simp [R,scaleWord_eq]
  have c : min B n = min M n := congrArg (min · n) e
  rw [tipLabels,size,gate_grid read S k L L R M,b,c,tip_tags read S k L L R M,a,tip_child]
  exact tip_join read S grid.1.2 u _ (tipKey l tags) (sourceValue grid.1.1.val)
    (tip_choice read S k L L R M)

theorem tip_rows (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    let ms := cullMasks a.k K Z L M a.bs (stretchRows a.qs)
    ms.map (tipLabels a.k L (min B n) a.qs) = (budRows read S B r K Z).map Prod.snd := by
  intro a L M ms
  have e := cull_grid read S a.k K Z L (thresholdWord B Z 1).1
  unfold ms
  change (cullMasks a.k K Z L M (packedMask S) (stretchRows (denseRows read))).map
    (tipLabels a.k L (min B n) (denseRows read)) = _
  rw [e]
  simp only [budRows,twigRows,List.map_map,Function.comp_def,tip_labels]
  rfl

#print axioms tip_mark
#print axioms tip_free
#print axioms tip_unique
#print axioms tip_jobs
#print axioms tip_split
#print axioms tip_mask
#print axioms tip_layer
#print axioms tip_child
#print axioms tip_tags
#print axioms tip_choice
#print axioms tip_touch
#print axioms tip_join
#print axioms tip_labels
#print axioms tip_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
