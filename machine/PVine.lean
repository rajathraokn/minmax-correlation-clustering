import PBough
import CorrelationClustering.AstraDeviceVineRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst


noncomputable def vineSizeProgram {f : Tape → Tape} (h : PolyComputes f) :
    PolyComputes (fun x => (vineSize (value (f x))).bits) := by
  have y := NatOps.add h (const_computes (1 : ℕ).bits)
  have p := NatOps.div (NatOps.mul h y) (const_computes (2 : ℕ).bits)
  simpa only [vineSize,value_bits] using p

noncomputable def vineIdProgram {f g : Tape → Tape} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x => (vineId (value (f x),value (g x))).bits) := by
  have c := NatOps.le hf hg
  have left := NatOps.add (vineSizeProgram hg) hf
  have right := NatOps.add (vineSizeProgram hf) hg
  have h := c.cond left right
  have eq (a b : ℕ) : (if decide (a ≤ b) then (vineSize b+a).bits else (vineSize a+b).bits) =
      (vineId (a,b)).bits := by
    by_cases he : a ≤ b
    · simp [he,vineId,max_eq_right he,min_eq_left he]
    · simp [he,vineId,max_eq_left (le_of_not_ge he),min_eq_right (le_of_not_ge he)]
  simpa only [value_bits,eq] using h

noncomputable def vineOffsetProgram {m d f g : Tape → Tape}
    (hm : PolyComputes m) (hd : PolyComputes d) (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x => (vineOffset (value (m x)) (value (d x))
      (value (f x),value (g x))).bits) := by
  have one := const_computes (1 : ℕ).bits
  have size := NatOps.mul hm (NatOps.mul hm (NatOps.mul hm hm))
  have stride := NatOps.div (NatOps.sub (NatOps.div hd size) one) (vineSizeProgram hm)
  have p := NatOps.add (NatOps.mul (vineIdProgram hf hg) stride) one
  simpa only [value_bits,vineOffset] using p

def vineCell (x : Tape) :=
  let v := extractPrefix x
  let p := discardPrefix x
  (frondIndex (value (extractPrefix v)) (value (discardPrefix v))
    (value (extractPrefix p)) (value (discardPrefix p)) + 2).bits

noncomputable def vineCellProgram : PolyComputes vineCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have n := a.comp a
  have i := b.comp a
  have j := b.comp b
  have z := NatOps.mul n (NatOps.mul n n)
  have off := NatOps.mul (a.comp b) (NatOps.mul n z)
  have col := NatOps.add (NatOps.mul i z) (NatOps.add (NatOps.mul j (NatOps.mul n n))
    (NatOps.add (NatOps.mul i n) j))
  have p := NatOps.add (NatOps.add off col) (const_computes (2 : ℕ).bits)
  simpa only [vineCell,frondIndex,squareIndex,value_bits,Function.comp_def] using p

theorem vine_cells (n j : ℕ) :
    WordList.mapWith vineCell (pairBits (pairBits (n.bits,j.bits),
      siftEdges ((List.range n).product (List.range n)))) = addrWords (frondPlan n j) := by
  simp only [siftEdges,WordList.mapWith_encode,addrWords,frondPlan,List.map_map,
    Function.comp_def,vineCell,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,value_bits]

noncomputable def vineBlock (x : Tape) :=
  let v := extractPrefix x
  let bs := extractPrefix v
  let m := WordList.lengthBits bs
  let p := discardPrefix x
  let i := value (extractPrefix p)
  let j := value (discardPrefix p)
  let d := value (discardPrefix v)
  let idx := vineOffset (value m) d (i,j)
  let grid := siftProduct (WordList.Indices.run bs)
  if decide (value m ≤ i) then [] else if decide (value m ≤ j) then [] else
    WordList.mapWith vineCell (pairBits (pairBits (m,idx.bits),grid))

noncomputable def vineApply {f g : Tape → Tape} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x => g (f x)) := hf.comp hg

noncomputable def vineBlockProgram : PolyComputes vineBlock := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := vineApply a a
  have m := vineApply bs WordList.lengthBits_computes
  have i := vineApply b a
  have j := vineApply b b
  have idx := vineOffsetProgram m (vineApply a b) i j
  have grid := vineApply (vineApply bs WordList.Indices.run_computes) siftProductProgram
  have row := vineApply ((m.pair idx).pair grid) (WordList.mapWith_computes vineCellProgram)
  have z := const_computes []
  unfold vineBlock
  dsimp only
  exact (NatOps.le m i).cond z ((NatOps.le m j).cond z row)

theorem vine_block (bs : Tape) (d : ℕ) (p : ℕ × ℕ) :
    vineBlock (pairBits (pairBits (flagWords bs,d.bits),siftEdge p)) =
      addrWords (vineSlots bs.length d p) := by
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have ids : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  simp only [vineBlock,siftEdge,extractPrefix_pairBits,discardPrefix_pairBits,len,ids,
    value_bits,sift_product,vine_cells,decide_eq_true_eq,vineSlots]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

def vineBuffer (x : Tape) := RationalArray.encode [0,1] ++ x

noncomputable def vineBufferProgram : PolyComputes vineBuffer :=
  (const_computes (RationalArray.encode [0,1])).append id_computes

theorem vine_buffer (xs : List ℚ) :
    vineBuffer (RationalArray.encode xs) = RationalArray.encode (0::1::xs) := by
  change _ = RationalArray.encode ([0,1] ++ xs)
  rw [vineBuffer,RationalArray.encode,RationalArray.encode,RationalArray.encode,
    List.map_append,WordList.encode_append]

noncomputable def vineBase (x : Tape) :=
  let bs := extractPrefix x
  let grid := siftProduct (WordList.Indices.run bs)
  let keys := WordList.mapWith vineCell
    (pairBits (pairBits (WordList.lengthBits bs,[]),grid))
  WordList.mapWith distCell (pairBits (vineBuffer (discardPrefix x),keys))

noncomputable def vineBaseProgram : PolyComputes vineBase := by
  have a := extractPrefix_computes
  have grid := (a.comp WordList.Indices.run_computes).comp siftProductProgram
  have k := ((a.comp WordList.lengthBits_computes).pair (const_computes [])).pair grid
  have p := ((discardPrefix_computes.comp vineBufferProgram).pair
    (k.comp (WordList.mapWith_computes vineCellProgram))).comp (WordList.mapWith_computes distCellProgram)
  simpa only [vineBase,Function.comp_def] using p

def vineParent (m : ℕ) (xs : List ℚ) :=
  (UnitBox.rootPlan m).map fun j => ((0:ℚ)::1::xs)[j]?.getD 0

theorem vine_base (bs : Tape) (xs : List ℚ) :
    vineBase (pairBits (flagWords bs,RationalArray.encode xs)) =
      RationalArray.encode (vineParent bs.length xs) := by
  have ids : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have e : frondPlan bs.length 0 = UnitBox.rootPlan bs.length := by
    simp only [frondPlan,UnitBox.rootPlan,List.product,List.map_flatMap,List.map_map,
      Function.comp_def,frondIndex,zero_mul,zero_add,squareIndex,UnitBox.rootSlot]
  rw [vineBase,extractPrefix_pairBits,discardPrefix_pairBits,vine_buffer,ids,len,sift_product,
    ← Nat.zero_bits,vine_cells,e,dist_cells]
  rfl

noncomputable def vineInput (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (flagWords bs,u.bits),RationalArray.encode xs)

noncomputable def vineRun (x : Tape) :=
  let v := extractPrefix x
  let bs := extractPrefix v
  let xs := discardPrefix x
  let ys := vineBase (pairBits (bs,xs))
  let es := boughRun (pairBits (v,ys))
  let slots := WordList.mapWith vineBlock (pairBits (pairBits (bs,WordList.lengthBits xs),es))
  WordList.mapWith (WordList.mapWith distCell) (pairBits (vineBuffer xs,slots))

noncomputable def vineRunProgram : PolyComputes vineRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := a.comp a
  have ys := (bs.pair b).comp vineBaseProgram
  have es := (a.pair ys).comp boughRunProgram
  have ctx := bs.pair (b.comp WordList.lengthBits_computes)
  have slots := (ctx.pair es).comp (WordList.mapWith_computes vineBlockProgram)
  have h := ((b.comp vineBufferProgram).pair slots).comp
    (WordList.mapWith_computes (WordList.mapWith_computes distCellProgram))
  simpa only [vineRun,Function.comp_def] using h

def vineRows (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  let es := sprigEdges bs u (vineParent bs.length xs)
  es.map fun p => (vineSlots bs.length xs.length p).map fun j => ((0:ℚ)::1::xs)[j]?.getD 0

theorem vine_run (bs : Tape) (u : ℕ) (xs : List ℚ) :
    vineRun (vineInput bs u xs) = distanceTable (vineRows bs u xs) := by
  have e (qs : List ℚ) : UnitBox.wireRow qs = RationalArray.encode qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih => rw [UnitBox.wireRow,ih]; rfl
  have h : boughRun (pairBits (pairBits (flagWords bs,u.bits),
      RationalArray.encode (vineParent bs.length xs))) =
      siftEdges (sprigEdges bs u (vineParent bs.length xs)) := by
    rw [← e]
    exact bough_result _ _ _
  have len : WordList.lengthBits (RationalArray.encode xs) = xs.length.bits := by
    rw [RationalArray.encode,WordList.lengthBits_encode,List.length_map]
  simp only [vineRun,vineInput,discardPrefix_pairBits,extractPrefix_pairBits,vine_base,
    vine_buffer,h,len,siftEdges,WordList.mapWith_encode,List.map_map,Function.comp_def,
    vine_block,dist_cells,distanceTable,vineRows]

noncomputable def vineRead (x : Tape) :=
  pairBits (vineBase (pairBits (extractPrefix (extractPrefix x),discardPrefix x)),vineRun x)

noncomputable def vineReadProgram : PolyComputes vineRead := by
  have p := (((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp
    vineBaseProgram).pair vineRunProgram
  unfold vineRead
  simpa only [Function.comp_def] using p

theorem vine_read (bs : Tape) (u : ℕ) (xs : List ℚ) :
    let x := vineInput bs u xs
    Nonempty (Turing.TM2OutputsInTime vineReadProgram.program.machine x
      (some (pairBits (RationalArray.encode (vineParent bs.length xs),distanceTable (vineRows bs u xs))))
      (vineReadProgram.time.eval x.length)) := by
  intro x
  have e : vineRead x =
      pairBits (RationalArray.encode (vineParent bs.length xs),distanceTable (vineRows bs u xs)) := by
    unfold vineRead x
    rw [vine_run]
    simp only [vineInput,extractPrefix_pairBits,discardPrefix_pairBits,vine_base]
  rw [← e]
  exact ⟨vineReadProgram.outputs x⟩

theorem vine_machine_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ (H : Finset (Fin n)) (rows : List (List ℚ)),
          let bs := packedMask H
          let input := vineInput bs (128*Z) (List.ofFn x)
          Nonempty (Turing.TM2OutputsInTime vineReadProgram.program.machine input
            (some (pairBits (RationalArray.encode a.qs,distanceTable rows)))
            (vineReadProgram.time.eval input.length)) ∧
          sprigRecord a.k Z B bs a.qs rows = (UnitBox.wireSplit a.v).2 := by
  intro vs
  rcases vine_root G r hr t out run with h | ⟨B,hB,x,eq,reply⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,fun fee => ⟨(reply fee).1,?_⟩⟩
    intro S K Z a
    obtain ⟨H,h⟩ := (reply fee).2 S K Z
    let bs := packedMask H
    let point := List.ofFn x
    have len : bs.length = n := by simp [bs,packedMask]
    have parent : vineParent bs.length point = a.qs := by
      rw [len]
      exact root_cells r x fee
    refine ⟨H,vineRows bs (128*Z) point,?_,?_⟩
    · have machine := vine_read bs (128*Z) point
      rw [parent] at machine
      exact machine
    · rw [← parent]
      unfold vineRows
      rw [len]
      exact h


#print axioms vineSizeProgram
#print axioms vineIdProgram
#print axioms vineOffsetProgram
#print axioms vineCell
#print axioms vineCellProgram
#print axioms vine_cells
#print axioms vineBlock
#print axioms vineApply
#print axioms vineBlockProgram
#print axioms vine_block
#print axioms vineBuffer
#print axioms vineBufferProgram
#print axioms vine_buffer
#print axioms vineBase
#print axioms vineBaseProgram
#print axioms vineParent
#print axioms vine_base
#print axioms vineInput
#print axioms vineRun
#print axioms vineRunProgram
#print axioms vineRows
#print axioms vine_run
#print axioms vineRead
#print axioms vineReadProgram
#print axioms vine_read
#print axioms vine_machine_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
