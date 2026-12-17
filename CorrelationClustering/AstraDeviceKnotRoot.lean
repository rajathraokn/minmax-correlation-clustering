import CorrelationClustering.AstraDeviceRindRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def knotRaw (U : Finset (Fin n)) (g : Finset (Fin n) → Fin n → Fin n)
    (p : Pass (Fin n)) (x : Fin n) :=
  (p.1 x,(if ∃ c ∈ p.2, p.1 c = p.1 x then g (U.filter fun w => p.1 w = p.1 x) else id) x)

theorem knot_raw (U : Finset (Fin n)) (g : Finset (Fin n) → Fin n → Fin n)
    (p : Pass (Fin n)) (c : Fin n) (hc : c ∈ p.2) :
    mark U g p c = some (knotRaw U g p c) ∧
    knotRaw U g p c = (p.1 c,g (U.filter fun w => p.1 w = p.1 c) c) := by
  constructor
  · exact if_pos (show ∃ a ∈ p.2, knotRaw U g p a = knotRaw U g p c from ⟨c,hc,rfl⟩)
  · rw [knotRaw,if_pos (show ∃ a ∈ p.2, p.1 a = p.1 c from ⟨c,hc,rfl⟩)]

theorem knot_mark (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) (p : Pass (Fin n)) (hp : p ∈ ps)
    (c : Fin n) (hc : c ∈ p.2) (x : Fin n) (hx : x ∈ U) :
    twigHit (twigRows (requests (List.finRange n) U ps) g) x.val
      (c.val,packedMask (U.filter fun w => p.1 w = p.1 c)) = true ↔
      mark U g p x = some (p.1 c,g (U.filter fun w => p.1 w = p.1 c) c) := by
  let rows := twigRows (requests (List.finRange n) U ps) g
  let P := U.filter fun w => p.1 w = p.1 c
  have mem : P ∈ requests (List.finRange n) U ps := by
    rw [requests,List.mem_dedup,jobs]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨c,by simp [enumerate,hc],rfl⟩⟩
  have bit : (packedMask P)[x.val]?.getD false = maskBit P x := by
    simp [packedMask,List.getElem?_map]
  have h : twigHit rows x.val (c.val,packedMask P) = true ↔
      p.1 x = p.1 c ∧ g P c = g P x := by
    simp only [twigHit,rows,bit,twig_read P _ g mem,Bool.and_eq_true,maskBit_iff,
      decide_eq_true_eq,Option.some.injEq,Fin.val_inj]
    simp [P,hx]
  rw [h,← (knot_raw U g p c hc).2]
  let key := knotRaw U g p
  change _ ↔ (if ∃ a ∈ p.2, key a = key x then some (key x) else none) = some (key c)
  have he : key x = key c ↔ p.1 x = p.1 c ∧ g P c = g P x := by
    change knotRaw U g p x = knotRaw U g p c ↔ _
    rw [(knot_raw U g p c hc).2,knotRaw,Prod.mk.injEq]
    apply and_congr_right
    intro e
    rw [e,if_pos (show ∃ a ∈ p.2, p.1 a = p.1 c from ⟨c,hc,rfl⟩)]
    exact eq_comm
  rw [← he]
  by_cases e : key x = key c
  · rw [if_pos (show ∃ a ∈ p.2, key a = key x from ⟨c,hc,e.symm⟩),Option.some.injEq]
  · split <;> simp [e]

theorem knot_witness (U : Finset (Fin n)) (g : Finset (Fin n) → Fin n → Fin n)
    (p : Pass (Fin n)) (x : Fin n) (h : mark U g p x ≠ none) :
    ∃ c ∈ p.2, mark U g p x = some (p.1 c,g (U.filter fun w => p.1 w = p.1 c) c) := by
  let key := knotRaw U g p
  change (if ∃ a ∈ p.2, key a = key x then some (key x) else none) ≠ none at h
  by_cases he : ∃ a ∈ p.2, key a = key x
  · obtain ⟨c,hc,e⟩ := he
    refine ⟨c,hc,?_⟩
    change (if ∃ a ∈ p.2, key a = key x then some (key x) else none) = _
    rw [if_pos (show ∃ a ∈ p.2, key a = key x from ⟨c,hc,e⟩),← e]
    exact congrArg some (knot_raw U g p c hc).2
  · exact (h (if_neg he)).elim

def knotHits (tags : List (ℕ × Tape)) (rows : TwigData) (x : ℕ) := tags.map (twigHit rows x)

theorem knot_hits (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) :
    let rows := twigRows (requests (List.finRange n) U ps) g
    let hits := knotHits (twigTags U ps) rows
    hits x.val = hits y.val ↔ codes U g ps x = codes U g ps y := by
  intro rows hits
  simp only [hits,knotHits,List.map_inj_left,codes]
  constructor
  · intro h p hp
    have test (c : Fin n) (hc : c ∈ p.2) :
        let v := some (p.1 c,g (U.filter fun w => p.1 w = p.1 c) c)
        mark U g p x = v ↔ mark U g p y = v := by
      intro v
      unfold v
      rw [← knot_mark U ps g p hp c hc x hx,← knot_mark U ps g p hp c hc y hy]
      exact iff_of_eq (congrArg (· = true) (h _ (List.mem_flatMap.mpr
        ⟨p,hp,List.mem_map.mpr ⟨c,by simp [enumerate,hc],rfl⟩⟩)))
    by_cases h₁ : mark U g p x = none
    · by_cases h₂ : mark U g p y = none
      · exact h₁.trans h₂.symm
      obtain ⟨c,hc,e⟩ := knot_witness U g p y h₂
      exact ((test c hc).mpr e).trans e.symm
    obtain ⟨c,hc,e⟩ := knot_witness U g p x h₁
    exact e.trans ((test c hc).mp e).symm
  · intro h tag ht
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    have mem : c ∈ p.2 := by simpa [enumerate] using hc
    apply Bool.eq_iff_iff.mpr
    rw [knot_mark U ps g p hp c mem x hx,knot_mark U ps g p hp c mem y hy,h p hp]

def knotKey (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) (x : ℕ) :=
  (knotHits tags rows x,if tags.any (twigHit rows x) then none else v[x]?)

theorem knot_key (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) (v : List ℕ) (f : Fin n → Fin n)
    (hv : ∀ i j : Fin n, v[i.val]? = v[j.val]? ↔ f i = f j)
    (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) :
    let rows := twigRows (requests (List.finRange n) U ps) g
    let key := knotKey (twigTags U ps) rows v
    key x.val = key y.val ↔
      splitKey (codes U g ps) (blank ps) f x = splitKey (codes U g ps) (blank ps) f y := by
  intro rows key
  have hit (i : Fin n) (hi : i ∈ U) :
      (twigTags U ps).any (twigHit rows i.val) = true ↔ codes U g ps i ≠ blank ps := by
    have t := twig_hit U ps g i hi
    dsimp only at t
    rw [t,ne_eq,codes,blank,List.map_inj_left]
    simp
  have eq := knot_hits U ps g x y hx hy
  dsimp only at eq
  simp only [key,knotKey,splitKey,Prod.mk.injEq,hit x hx,hit y hy,rows,eq]
  apply and_congr_right
  intro e
  rw [e]
  by_cases h : codes U g ps y = blank ps <;> simp [h,hv]

def knotIndex (n : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) (x : ℕ) :=
  some (rep (List.range n) (knotKey tags rows v) x)

theorem knot_index (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) (x y : Fin n) :
    knotIndex n tags rows v x.val = knotIndex n tags rows v y.val ↔
      knotKey tags rows v x.val = knotKey tags rows v y.val := by
  let key := knotKey tags rows v
  let vs := List.finRange n
  let g := fun i : Fin n => key i.val
  have e (i : Fin n) : rep (List.range n) key i.val = (rep vs g i).val := by
    rw [← List.map_coe_finRange]
    simp only [rep,List.find?_map,Function.comp_def,vs,g]
    cases (List.finRange n).find? (fun j => decide (key j.val = key i.val)) <;> rfl
  change some (rep (List.range n) key x.val) = some (rep (List.range n) key y.val) ↔ _
  rw [Option.some.injEq,e,e,Fin.val_inj,rep_eq (fun i => List.mem_finRange i)]

theorem knot_congr (d : Fin n → Fin n → ℚ) (S U : Finset (Fin n)) (μ : ℚ)
    (p : Fin n → Option (Fin n)) (f g : Fin n → Fin n)
    (h : ∀ x y, x ∈ U → y ∈ U → (f x = f y ↔ g x = g y)) :
    joinParts (List.finRange n) d S U μ p f = joinParts (List.finRange n) d S U μ p g := by
  let touch := fun (l : Fin n → Fin n) i =>
    ∃ a ∈ U, l a = i ∧ ∃ b ∈ S, b ∉ U ∧ d b a < μ/4
  have ht (x : Fin n) (hx : x ∈ U) : touch f (f x) ↔ touch g (g x) := by
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    rw [h a x ha hx]
  have e (x y : Fin n) :
      attach U p f (touch f) x = attach U p f (touch f) y ↔
      attach U p g (touch g) x = attach U p g (touch g) y := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [attach,hx,hy,true_and,ht x hx,ht y hy]
      split <;> split <;> simp [h x y hx hy]
    · simp [attach,hx,hy,ht x hx]
      split <;> simp
    · simp [attach,hx,hy,ht y hy]
      split <;> simp
    · simp [attach,hx,hy]
  funext i
  change rep (List.finRange n) (attach U p f (touch f)) i =
    rep (List.finRange n) (attach U p g (touch g)) i
  simp only [rep,e]

theorem knot_attach (read : Query (Fin n)) (S U : Finset (Fin n)) (u : ℕ)
    (ps : List (Pass (Fin n))) (g : Finset (Fin n) → Fin n → Fin n)
    (v : List ℕ) (f : Fin n → Fin n)
    (hv : ∀ i j : Fin n, v[i.val]? = v[j.val]? ↔ f i = f j)
    (p : ℕ → Option ℕ) (q : Fin n → Option (Fin n))
    (h : ∀ x : Fin n, p x.val = (q x).map Fin.val) :
    let vs := List.finRange n
    let rows := twigRows (requests vs U ps) g
    let k := knotIndex n (twigTags U ps) rows v
    let key := tipAttach (packedMask S) (packedMask U) u (stretchRows (denseRows read)) p k
    let b := (labelTable vs (splitKey (codes U g ps) (blank ps) f)).1
    (List.range n).map (rep (List.range n) key) =
      barkVec (joinParts vs (readMatrix vs read).1 S U (1/u) q b) := by
  intro vs rows k key b
  let a := rep vs (fun i : Fin n => k i.val)
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have eq (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) : a x = a y ↔ b x = b y := by
    unfold a b k
    rw [(labelTable_spec all _).1,rep_eq all,rep_eq all,knot_index]
    exact knot_key U ps g v f hv x y hx hy
  rw [← knot_congr _ _ _ _ _ _ _ eq]
  exact tip_join read S U u p k q h

theorem knot_branch (get : Fin n → Fin n → ℚ × ℕ) (H Q : Finset (Fin n)) (v : List ℕ)
    (hv : if 1 < Q.card then ∃ g : Fin n → Fin n, v = barkVec g else v = []) :
    let vs := List.finRange n
    let f := (indexedBranch vs get H Q (fun _ _ _ => (barkDecode v,0))).1.1.1
    ∀ x y : Fin n, v[x.val]? = v[y.val]? ↔ f x = f y := by
  intro vs f x y
  by_cases hh : 1 < Q.card
  · rw [if_pos hh] at hv
    obtain ⟨g,rfl⟩ := hv
    simp [f,indexedBranch,hh,bark_read,barkVec,List.getElem?_map,barkDecode,Fin.val_inj]
  · rw [if_neg hh] at hv
    subst v
    have unit : rep vs (fun _ => ()) x = rep vs (fun _ => ()) y :=
      (rep_eq (fun i => List.mem_finRange i) _ x y).mpr rfl
    simp [f,indexedBranch,hh,unit]

set_option maxHeartbeats 1500000 in
theorem knot_layer (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (v : List ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let u := (scaleWord k Z).1.1
    let m := (count K Z).1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2.map viewPass
    let h := layerHeavy vs get S m u L k M child
    let ys := crownRows read S k K Z L M child
    let key := knotIndex n (twigTags U ps) ys v
    let z := tipAttach (packedMask S) (packedMask U) u (stretchRows (denseRows read))
      (tipChoice k K Z (packedMask S) (stretchRows (denseRows read))) key
    (if 1 < h.2.card then ∃ g : Fin n → Fin n, v = barkVec g else v = []) →
    (List.range n).map (rep (List.range n) z) =
      barkVec (indexedLayer vs get S m u L k M child
        (fun _ _ _ => (barkDecode v,0)) (fun _ _ => 0)).1.1 := by
  intro vs get u m grid U ps h ys key z hv
  let g := fun P => (child P).1
  let H := U.filter fun x => codes U g ps x = blank ps
  let Q := (indexedPack vs get u (enumerate vs H)).1.1
  let f := (indexedBranch vs get H Q (fun _ _ _ => (barkDecode v,0))).1.1.1
  let b := (labelTable vs (splitKey (codes U g ps) (blank ps) f)).1
  obtain ⟨_,eq,len⟩ := crown_keys get S m u L k M
  rw [eq] at len
  have cache : (runJobs vs U ps child).1 = codes U g ps := crown_cache _ _ _ len
  have eh : h = (H,Q) := by
    simp only [h,layerHeavy,← sourceGrid_spec,viewWork,viewPass]
    rw [cache]
  rw [eh] at hv
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have cap : 4*u ≤ 32768*Z := by simp only [u,scaleWord_eq]; omega
  have join := (indexedJoin_spec all (List.nodup_finRange n) read S U 0 k Z u
    (sourceValue grid.1.1.val) b cap).1
  have er : ys = twigRows (requests vs U ps) g := by
    exact congrArg (fun ds => twigRows ds g) eq
  simp only [indexedLayer,← sourceGrid_spec,viewWork,viewPass]
  rw [cache]
  change _ = barkVec (indexedJoin vs (meterMatrix vs read).1 S U u
    (sourceValue grid.1.1.val) b).1.1
  rw [join,join_eq,(joinTable_spec all _ _ _ _ _ _).1]
  unfold z key
  rw [er]
  exact knot_attach read S U u ps g v f (knot_branch get H Q v hv) _
    (sourceValue grid.1.1.val) (tip_choice read S k K Z L M)

def knotMerge (k K Z L M : ℕ) (bs : Tape) (qs : List ℚ) (ys : List (List ℕ)) (v : List ℕ) :=
  let xs := stretchRows qs
  let pass := budPass k K Z L M bs xs
  let rows := (cullMasks k K Z L M bs xs).zip ys
  let key := knotIndex bs.length pass.2 rows v
  let z := tipAttach bs pass.1 (128*Z) xs (tipChoice k K Z bs xs) key
  (List.range bs.length).map (rep (List.range bs.length) z)

set_option maxHeartbeats 1500000 in
theorem knot_merge (f : BarkFrame n) (v : List ℕ)
    (hv : if 1 < (f.h f.answers).2.card then ∃ g : Fin n → Fin n, v = barkVec g else v = []) :
    knotMerge f.k f.K f.Z f.p.2.1 (min f.M n) (packedMask f.S) (denseRows f.w) f.answers v =
      f.finish f.answers v := by
  rw [bark_frame] at hv
  have l := knot_layer f.w f.S f.k f.K f.Z f.p.2.1 f.M f.light v hv
  have len : (packedMask f.S).length = n := by simp [packedMask]
  have u : 128*f.Z = (scaleWord f.k f.Z).1.1 := by rw [scaleWord_eq]
  have zip := crown_zip f.w f.S f.k f.K f.Z f.p.2.1 f.M f.light
  dsimp only at zip
  rw [crown_labels] at zip
  change (cullMasks f.k f.K f.Z f.p.2.1 (min f.M n) (packedMask f.S)
    (stretchRows (denseRows f.w))).zip f.answers = _ at zip
  rw [knotMerge,len,bud_grid,zip,u]
  refine l.trans ?_
  have eq := bark_jobs f.get f.S f.m f.p.1 f.p.2.1 f.k f.M f.light
  dsimp only at eq
  dsimp only [BarkFrame.finish,BarkFrame.answers,BarkFrame.ds,crownChildren,indexedLayer]
  dsimp only [BarkFrame.get,BarkFrame.p,BarkFrame.m] at eq ⊢
  rw [eq]

def knotReturn (f : BarkFrame n) (ys : List (List ℕ)) (v : List ℕ) :=
  knotMerge f.k f.K f.Z f.p.2.1 (min f.M n) (packedMask f.S) (denseRows f.w) ys v

theorem knot_return (f : BarkFrame n) :
    let v := if 1 < (f.h f.answers).2.card then barkVec (f.heavy f.answers).1 else []
    knotReturn f f.answers v = barkVec f.result.1 := by
  intro v
  refine (knot_merge f v ?_).trans (bark_return f v (fun h => if_pos h))
  unfold v
  split
  · exact ⟨_,rfl⟩
  · rfl

def knotStep (x : BarkState n) : BarkState n × List (ArborOp n) :=
  match x with
  | .feed f [] ys st =>
    if 1 < (f.h ys).2.card then barkStep x else (.done (knotReturn f ys []) st,[])
  | .done v (.heavy f ys :: st) => (.done (knotReturn f ys v) st,[none])
  | _ => barkStep x

theorem knot_step (r : ℕ) (x : BarkState n) (h : RindSafe r x) : knotStep x = barkStep x := by
  cases x with
  | call | halt => rfl
  | feed f ps ys st =>
    cases ps with
    | cons => rfl
    | nil =>
      obtain ⟨_,eq,_⟩ := h
      simp only [crownLabels,List.map_nil,List.append_nil] at eq
      subst ys
      rw [knotStep]
      split
      · rfl
      · rename_i hn
        rw [barkStep,if_neg hn,knotReturn,knot_merge f [] (by rw [if_neg hn])]
  | done v st =>
    cases st with
    | nil => rfl
    | cons c st =>
      cases c with
      | light => rfl
      | heavy f ys =>
        rw [RindSafe,RindStack] at h
        obtain ⟨rfl,hh,rfl,_⟩ := h
        rw [knotStep,knotReturn,knot_merge f _ (by rw [if_pos hh]; exact ⟨_,rfl⟩)]
        rfl

def knotTick (x : BarkState n × List (ArborOp n)) :=
  let a := knotStep x.1
  (a.1,x.2 ++ a.2)

theorem knot_trace (G : SignedGraph (Fin n)) (r i : ℕ) (hn : 0 < n) :
    knotTick^[i] (barkInitial G r,[]) = barkTick^[i] (barkInitial G r,[]) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := knot_step r _ (rind_safe G hn r i)
    unfold rindAt at e
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,knotTick,e]
    rfl

theorem knot_run (G : SignedGraph (Fin n)) (r : ℕ) (hn : 0 < n) :
    ∃ t ≤ 4*binaryWork G r, knotTick^[t] (barkInitial G r,[]) =
      (.halt (barkVec (indexedRun G r).1),(arborRun G r).2) := by
  obtain ⟨t,le,ok⟩ := bark_run G r
  exact ⟨t,le,(knot_trace G r t hn).trans ok⟩

#print axioms knot_raw
#print axioms knot_mark
#print axioms knot_witness
#print axioms knot_hits
#print axioms knot_key
#print axioms knot_index
#print axioms knot_congr
#print axioms knot_attach
#print axioms knot_branch
#print axioms knot_layer
#print axioms knot_merge
#print axioms knot_return
#print axioms knot_step
#print axioms knot_trace
#print axioms knot_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
