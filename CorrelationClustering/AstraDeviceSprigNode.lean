import CorrelationClustering.AstraDeviceBoughTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sprigPairs (n : ℕ) := (List.finRange n).product (List.finRange n)

def sprigValue (read : Query (Fin n)) (h : History (Fin n)) (p : Fin n × Fin n) :=
  (read (h,p.1,p.2,p.1,p.2)).1

theorem sprig_dense (read : Query (Fin n)) :
    denseRows read = (sprigPairs n).map (sprigValue read []) := by
  have e := congrArg Prod.fst ((meterMatrix_spec (List.finRange n) read).1)
  rw [readMatrix_eq (fun j => List.mem_finRange j)] at e
  apply List.map_congr_left
  intro p _
  exact congrFun (congrFun e p.1) p.2

def sprigWeight (m : ℕ) (xs : List ℚ) (p : ℕ × ℕ) :=
  min (rankWeight m (stretchRows xs) p) (rankWeight m (stretchRows xs) p.swap)

theorem sprig_weight (read : Query (Fin n)) (p : Fin n × Fin n) :
    let get := (meterMatrix (List.finRange n) read).1
    sprigWeight n (denseRows read) (rankEdge p) =
      (Mix.prob (fun a b => (get a b).1) (boughPair p)).1 := by
  intro get
  simp only [sprigWeight,rankWeight,rankEdge,Prod.swap,choice_distance,
    boughPair,Mix.prob,Sym2.lift_mk,Mix.cell,minCell_eq,get]

theorem sprig_zip {α β γ δ : Type} (ps : List α) (f : α → β) (g : α → γ)
    (u : β → γ → δ) :
    List.zipWith u (ps.map f) (ps.map g) = ps.map (fun p => u (f p) (g p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,List.map_cons]

def sprigRead (read : Query (Fin n)) (p : ℕ × ℕ) :=
  if h : p.1 < n ∧ p.2 < n then
    (sprigPairs n).map (sprigValue read [s(⟨p.1,h.1⟩,⟨p.2,h.2⟩)])
  else []

theorem sprig_read (read : Query (Fin n)) (p : Fin n × Fin n) :
    sprigRead read (rankEdge p) = (sprigPairs n).map (sprigValue read [boughPair p]) := by
  rw [sprigRead,dif_pos (show (rankEdge p).1 < n ∧ (rankEdge p).2 < n from ⟨p.1.isLt,p.2.isLt⟩)]
  rfl

def sprigSum (m : ℕ) (xs : List ℚ) (es : List (ℕ × ℕ)) (rows : List (List ℚ)) :=
  (es.zip rows).foldr (fun z acc =>
    let w := sprigWeight m xs z.1
    List.zipWith (fun x y => x/w+y) z.2 acc) (List.replicate xs.length 0)

def sprigExtra (read : Query (Fin n)) (es : List (Fin n × Fin n)) (p : Fin n × Fin n) :=
  let get := (meterMatrix (List.finRange n) read).1
  (Mix.fold (fun a b => (get a b).1) (fun e => read ([e],p.1,p.2,p.1,p.2))
    (es.map boughPair)).1

theorem sprig_fold (read : Query (Fin n)) (es : List (Fin n × Fin n)) :
    sprigSum n (denseRows read) (es.map rankEdge) ((es.map rankEdge).map (sprigRead read)) =
      (sprigPairs n).map (sprigExtra read es) := by
  induction es with
  | nil =>
    have h : sprigExtra read [] = fun _ => 0 := by funext p; rfl
    simp [sprigSum,h,sprig_dense,List.map_const']
  | cons q qs ih =>
    simp only [sprigSum,List.map_cons,List.zip_cons_cons,List.foldr_cons] at ih ⊢
    rw [ih,sprig_read,sprig_zip,sprig_weight]
    apply List.map_congr_left
    intro p _
    simp [sprigExtra,sprigValue,Mix.fold,field_eq]

def sprigMatrix (m K : ℕ) (xs : List ℚ) (es : List (ℕ × ℕ)) (rows : List (List ℚ)) :=
  List.zipWith (fun x y => (x+y)/(K : ℚ)) xs (sprigSum m xs es rows)

theorem sprig_matrix (read : Query (Fin n)) (es : List (Fin n × Fin n)) (K : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let ps := es.map rankEdge
    sprigMatrix n K (denseRows read) ps (ps.map (sprigRead read)) =
      denseRows (Mix.query read (fun a b => (get a b).1) (es.map boughPair) K) := by
  intro get ps
  unfold ps
  rw [sprigMatrix,sprig_fold,sprig_dense,sprig_zip,sprig_dense]
  apply List.map_congr_left
  intro p _
  simp [sprigValue,sprigExtra,Mix.query,field_eq,get]

def sprigEdges (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  boughEdges bs.length (graftTree bs u (stretchRows xs))

theorem sprig_row (read : Query (Fin n)) (H : Finset (Fin n)) (u K : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    let es := sprigEdges (packedMask H) u (denseRows read)
    sprigMatrix n K (denseRows read) es (es.map (sprigRead read)) =
      denseRows (Mix.prepare vs read (fun a b => (get a b).1) F K).1 := by
  intro vs get Q F es
  obtain ⟨qs,ha,hb,_⟩ := bough_query read H u K (fun a b => (get a b).1)
  have he : es = qs.map rankEdge := by
    unfold es sprigEdges
    rw [show (packedMask H).length = n by simp [packedMask],ha]
  rw [he,sprig_matrix,← hb]

def sprigRecord (k Z B : ℕ) (bs : Tape) (xs : List ℚ) (rows : List (List ℚ)) :=
  let u := 128*Z
  let l := limbCount u bs xs
  let es := sprigEdges bs u xs
  limbRecord k Z B bs xs (sprigMatrix bs.length l xs es rows)

theorem sprig_record (read : Query (Fin n)) (H : Finset (Fin n)) (B r Z : ℕ) :
    let k := (startWord n r).1.1
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get (scaleWord k Z).1.1 (enumerate vs H)).1.1
    let es := sprigEdges (packedMask H) (128*Z) (denseRows read)
    sprigRecord k Z (min B n) (packedMask H) (denseRows read) (es.map (sprigRead read)) =
      jobRecords read Q H B r Z := by
  intro k vs get Q es
  have scale : (scaleWord k Z).1.1 = 128*Z := by rw [scaleWord_eq]
  have count : limbCount (128*Z) (packedMask H) (denseRows read) = Q.card := by
    unfold Q
    rw [scale,limb_count]
  have e : (enumerate (List.finRange n) Q).toFinset.card = Q.card := by
    rw [enum_eq (fun i => List.mem_finRange i)]
  have g : (scaleWord (startWord n r).1.1 Z).1.2.2 = heavyZ k Z := by rw [scaleWord_eq]
  let src := (Mix.prepare vs read (fun a b => (get a b).1) (tapeTree vs get Q).1 Q.card).1
  have row : sprigMatrix n Q.card (denseRows read) es (es.map (sprigRead read)) =
      denseRows src := by
    unfold src Q
    rw [scale]
    exact sprig_row read H (128*Z) _
  unfold sprigRecord limbRecord jobRecords
  simp only [show (packedMask H).length = n by simp [packedMask],count,e,g]
  split
  · have eq := shell_job src H B r Q.card (heavyZ k Z)
    rw [← row] at eq
    exact eq
  · rfl

theorem sprig_node (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    ∃ H : Finset (Fin n),
      let es := sprigEdges (packedMask H) (128*Z) (denseRows read)
      sprigRecord a.k Z (min B n) (packedMask H) a.qs (es.map (sprigRead read)) =
        (UnitBox.wireSplit a.v).2 := by
  intro a
  let k := (startWord n r).1.1
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  have e : ∃ H : Finset (Fin n), (UnitBox.wireSplit a.v).2 = jobRecords read
      (indexedPack vs get (scaleWord k Z).1.1 (enumerate vs H)).1.1 H B r Z := by
    unfold a nodeTask
    simp only [← reply_pair,UnitBox.wire_split]
    exact ⟨_,rfl⟩
  obtain ⟨H,h⟩ := e
  exact ⟨H,(sprig_record read H B r Z).trans h.symm⟩

theorem sprig_card (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n)))
    (f : Fin n → Fin n) (ok : KruskalInv Finset.univ F f) :
    (kruskal ps F f).1.card ≤ n-1 := by
  induction ps generalizing F f with
  | nil =>
    rw [kruskal]
    change F.card ≤ n-1
    have h := ok.card
    rw [Finset.card_univ,Fintype.card_fin] at h
    by_cases hn : n = 0
    · omega
    · have hpos := (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin n) from
        ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩)).image f
      have := hpos.card_pos
      omega
  | cons p ps ih =>
    rw [kruskal]
    split
    · exact ih F f ok
    · exact ih _ _ (ok.merge (Finset.mem_univ _) (Finset.mem_univ _) (by assumption))

theorem sprig_length (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    (sprigEdges (packedMask H) u (denseRows read)).length ≤ n-1 := by
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  let Q := (indexedPack vs get u (enumerate vs H)).1.1
  have all : ∀ i, i ∈ vs := fun _ => List.mem_finRange _
  obtain ⟨qs,ha,_,nd,eq⟩ := bough_tree read H u
  have same : (tapeTree vs get Q).1 = (kruskal (sortedPairs vs get Q) ∅ id).1 :=
    (tapeTree_spec all get Q).1.trans (sweep_spec all _ ∅ id).1
  have h : (qs.map boughPair).toFinset.card ≤ n-1 := by
    rw [eq]
    exact (congrArg Finset.card same).le.trans (sprig_card _ _ _ (kruskalInv_init _))
  rw [List.toFinset_card_of_nodup nd,List.length_map] at h
  rw [sprigEdges,show (packedMask H).length = n by simp [packedMask],ha,List.length_map]
  exact h

theorem sprig_reads (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let es := sprigEdges (packedMask H) u (denseRows read)
    let rows := es.map (sprigRead read)
    rows.flatten.length = es.length * (n*n) ∧ rows.flatten.length ≤ (n-1)*(n*n) := by
  intro es rows
  obtain ⟨qs,ha,_⟩ := bough_tree read H u
  have e : es = qs.map rankEdge := by
    unfold es sprigEdges
    rw [show (packedMask H).length = n by simp [packedMask],ha]
  have h : rows.flatten.length = es.length * (n*n) := by
    unfold rows
    rw [e]
    have aux (ps : List (Fin n × Fin n)) :
        ((ps.map rankEdge).map (sprigRead read)).flatten.length = (ps.map rankEdge).length * (n*n) := by
      induction ps with
      | nil => simp
      | cons q ps ih =>
        rw [List.map_cons,List.map_cons,List.flatten_cons,List.length_append,ih,sprig_read,
          List.length_map,List.length_cons,Nat.succ_mul]
        have len : (sprigPairs n).length = n*n := by
          exact (List.length_product _ _).trans (by rw [List.length_finRange])
        rw [len,Nat.add_comm]
    exact aux qs
  exact ⟨h,h.le.trans (Nat.mul_le_mul_right _ (sprig_length read H u))⟩

#print axioms sprig_dense
#print axioms sprig_weight
#print axioms sprig_zip
#print axioms sprig_read
#print axioms sprig_fold
#print axioms sprig_matrix
#print axioms sprig_row
#print axioms sprig_record
#print axioms sprig_node
#print axioms sprig_card
#print axioms sprig_length
#print axioms sprig_reads
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
