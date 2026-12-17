import CorrelationClustering.AstraDeviceVineRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def petalBudget (qs : List ℚ) := (qs.map fun q => digits q + 1).sum

theorem petal_sum (qs : List ℚ) : Width (petalBudget qs) qs.sum := by
  induction qs with
  | nil => simp [Width,petalBudget]
  | cons q qs ih =>
    rw [List.sum_cons]
    refine ((fits_digits q).add ih).mono ?_
    simp only [petalBudget,List.map_cons,List.sum_cons]
    omega

def petalSize (q : ℚ) := 2*(q.num.natAbs.size+1)+1+q.den.size

theorem petal_partial (qs : List ℚ) (i : ℕ) :
    petalSize (qs.take i).sum ≤ 3*petalBudget (qs.take i) + 6 := by
  have h := digits_le (petal_sum (qs.take i))
  unfold digits at h
  unfold petalSize
  omega

abbrev PetalEntry := (ℕ × ℕ) × List ℚ

def petalAt (xs : List ℚ) (i : ℕ) := xs[i]?.getD 0

def petalTerm (m : ℕ) (xs : List ℚ) (i : ℕ) (z : PetalEntry) :=
  petalAt z.2 i / sprigWeight m xs z.1

theorem petal_cells (xs : List ℚ) :
    (List.range xs.length).map (petalAt xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro j _ hj
    simp [petalAt,List.getElem?_eq_getElem hj]

theorem petal_fold (m : ℕ) (xs : List ℚ) (zs : List PetalEntry)
    (len : ∀ z ∈ zs, z.2.length = xs.length) :
    zs.foldr (fun z acc =>
      List.zipWith (fun x y => x / sprigWeight m xs z.1 + y) z.2 acc)
      (List.replicate xs.length 0) =
    (List.range xs.length).map fun i => (zs.map (petalTerm m xs i)).sum := by
  induction zs with
  | nil => simp [List.map_const']
  | cons z zs ih =>
    have hz : (List.range xs.length).map (petalAt z.2) = z.2 := by
      rw [← len z List.mem_cons_self,petal_cells]
    rw [List.foldr_cons,ih (fun a ha => len a (List.mem_cons_of_mem _ ha))]
    conv => lhs; arg 2; rw [← hz]
    rw [sprig_zip]
    simp only [List.map_cons,List.sum_cons,petalTerm]

def petalCell (m K : ℕ) (xs : List ℚ) (zs : List PetalEntry) (i : ℕ) :=
  (petalAt xs i + (zs.map (petalTerm m xs i)).sum) / (K : ℚ)

theorem petal_matrix (m K : ℕ) (xs : List ℚ) (es : List (ℕ × ℕ)) (rows : List (List ℚ))
    (len : ∀ row ∈ rows, row.length = xs.length) :
    (List.range xs.length).map (petalCell m K xs (es.zip rows)) =
      sprigMatrix m K xs es rows := by
  have h : ∀ z ∈ es.zip rows, z.2.length = xs.length :=
    fun z hz => len _ (List.of_mem_zip hz).2
  rw [sprigMatrix,sprigSum,petal_fold m xs _ h]
  conv => rhs; arg 2; rw [← petal_cells xs]
  rw [sprig_zip]
  rfl

def petalRows (bs : Tape) (u : ℕ) (xs point : List ℚ) :=
  (sprigEdges bs u xs).map fun p =>
    (vineSlots bs.length point.length p).map (petalAt ((0:ℚ)::1::point))

theorem petal_rows (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (H : Finset (Fin n)) (u : ℕ) :
    let read := slotQuery r x fee
    let bs := packedMask H
    let xs := denseRows read
    let rows := petalRows bs u xs (List.ofFn x)
    rows = (sprigEdges bs u xs).map (sprigRead read) ∧
      ∀ row ∈ rows, row.length = xs.length := by
  intro read bs xs rows
  have hn : bs.length = n := by simp [bs,packedMask]
  have eq : rows = (sprigEdges bs u xs).map (sprigRead read) := by
    unfold rows petalRows
    apply List.map_congr_left
    intro p _
    rw [hn,List.length_ofFn,vine_slots,fern_direct n r hr,fern_slots n r hr]
    exact frond_read r x fee hr p
  refine ⟨eq,?_⟩
  let get := (meterMatrix (List.finRange n) read).1
  obtain ⟨ps,ha,_⟩ := bough_query read H u 0 (fun a b => (get a b).1)
  have he : sprigEdges bs u xs = ps.map rankEdge := by
    unfold sprigEdges
    rw [hn]
    exact ha
  rw [eq,he]
  intro row h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  rw [sprig_read,List.length_map]
  simp [xs,sprig_dense]

def petalTransform (bs : Tape) (u : ℕ) (xs point : List ℚ) :=
  let es := sprigEdges bs u xs
  let rows := petalRows bs u xs point
  (List.range xs.length).map (petalCell bs.length (limbCount u bs xs) xs (es.zip rows))

theorem petal_source (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (H : Finset (Fin n)) (u : ℕ) :
    let read := slotQuery r x fee
    let bs := packedMask H
    let xs := denseRows read
    let ys := petalTransform bs u xs (List.ofFn x)
    ys = sprigMatrix bs.length (limbCount u bs xs) xs (sprigEdges bs u xs)
      ((sprigEdges bs u xs).map (sprigRead read)) ∧
    ∃ src : Query (Fin n), ys = denseRows src := by
  intro read bs xs ys
  obtain ⟨eq,len⟩ := petal_rows r x fee hr H u
  unfold ys petalTransform
  rw [petal_matrix _ _ _ _ _ len,eq]
  refine ⟨rfl,?_⟩
  have hn : bs.length = n := by simp [bs,packedMask]
  rw [hn]
  exact ⟨_,sprig_row read H u (limbCount u bs xs)⟩

theorem petal_job (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    ∃ H : Finset (Fin n), let bs := packedMask H
      let ys := petalTransform bs (128*Z) a.qs (List.ofFn x)
      (∃ src : Query (Fin n), ys = denseRows src) ∧
      limbRecord a.k Z (min B n) bs a.qs ys = (UnitBox.wireSplit a.v).2 := by
  intro a
  obtain ⟨H,h⟩ := sprig_node (slotQuery r x fee) S B r K Z
  obtain ⟨eq,src⟩ := petal_source r x fee hr H (128*Z)
  refine ⟨H,src,?_⟩
  exact (congrArg (limbRecord a.k Z (min B n) (packedMask H) a.qs) eq).trans h

theorem petal_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ H : Finset (Fin n), let bs := packedMask H
          let ys := petalTransform bs (128*Z) a.qs (List.ofFn x)
          (∃ src : Query (Fin n), ys = denseRows src) ∧
          limbRecord a.k Z B bs a.qs ys = (UnitBox.wireSplit a.v).2 := by
  intro vs
  rcases root_reply G r t out run with h | ⟨B,hB,x,eq,hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,fun fee => ⟨hw fee,?_⟩⟩
    intro S K Z
    simpa only [min_eq_left hB] using petal_job r x fee hr S B K Z

#print axioms petal_sum
#print axioms petal_partial
#print axioms petal_cells
#print axioms petal_fold
#print axioms petal_matrix
#print axioms petal_rows
#print axioms petal_source
#print axioms petal_job
#print axioms petal_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
