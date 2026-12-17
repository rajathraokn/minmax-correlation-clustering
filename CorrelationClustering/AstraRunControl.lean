import CorrelationClustering.AstraGridControl
import CorrelationClustering.AstraIndexedRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Uncharged steps of runJobs with k passes: list each pass's certified set and filter U
per center, append the jobs, walk the dedup and child tables, build the code table
(pass map, memo, per vertex one entry per pass) and two tabulated tables per pass. -/
def jobsSteps (n k : ℕ) :=
  k*(n*(n+3)+1+(n+1)*(n+2)) + 3*(n+1) + (k+1) + 4*(n+1) + n*(k+1) + k*(8*(n+1)) + (n+1) + 4

/-- Filter U by comparing each vertex's mark list (k entries) with the blank marks. -/
def heavySteps (n k : ℕ) := n*(k+2)+1

/-- meterPack over at most n heavy vertices: list them, and per vertex one meterAny
(a meterSelect over the current packing) and one insert. -/
def packSteps (n : ℕ) := n*(n+3)+1 + n*(n*(n+3)+1 + 5*(n+1) + (n+1)^2 + (n+3)) + 1

/-- labelTable on split keys: the entry list, the tabulated table, and two key
evaluations per vertex, each comparing mark lists of length k. -/
def labelSteps (n k : ℕ) := 5*(n+1) + 2*n*(k+2)

/-- meterJoin: a meterSelect over U whose rows each run a meterAny over S with a
membership walk of U per candidate, then labelTable on attach, which rebuilds the
image of the hit set per vertex. -/
def joinSteps (n : ℕ) :=
  (n*(n+3)+1) + 5*(n+1) + (n+1)^2 +
    n*((n*(n+3)+1) + 5*(n+1) + (n+1)^2 + n*(n+2) + 2) + 5*(n+1) +
    2*n*((n+1)^2 + 2*(n+1) + 3) + 4

/-- Control of one meterLayer, excluding the child and next calls themselves. It follows
the executed grid, its passes, the jobs table, the heavy set and the packing. -/
def layerControl (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ)
    (child : Finset V → Result V) : ℕ :=
  let grid := meterGrid xs d S m u L k M
  let U := grid.1.1.1.1.2
  let ps := grid.1.1.1.2
  let tab := runJobs xs U ps child
  let Hs := U.filter (fun v => tab.1 v = blank ps)
  let Q := (meterPack xs d u (enumerate xs Hs)).1.1
  gridControl xs d S m u L k M + jobsSteps xs.length ps.length +
    heavySteps xs.length ps.length + packSteps xs.length +
    ((xs.length*(Q.card+3)+1) + (if 1 < Q.card then treeSteps xs d (enumerate xs Q) else 0) + 4) +
    labelSteps xs.length ps.length + joinSteps xs.length + 8

theorem layerControl_le {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (S : Finset V)
    (m u L k M Z : ℕ) (child : Finset V → Result V) :
    layerControl xs d S m u L k M child ≤ (room xs d m k Z)^7 := by
  obtain ⟨hn,-,hk,-,-,-⟩ := room_bounds xs d m k Z
  have gc := gridControl_le all d S m u L k M Z
  have cl : ∀ (U : Finset V) (j : ℕ) (T : Finset V),
      (meterCover xs d U L k j T).1.1.1.length = j := by
    intro U j
    induction j with
    | zero => intro T; simp [meterCover]
    | succ j ih => intro T; simp [meterCover,ih]
  have hps : (meterGrid xs d S m u L k M).1.1.1.2.length = k := by
    simp only [meterGrid]
    exact cl _ _ _
  have tr : ∀ Q : Finset V, (if 1 < Q.card then treeSteps xs d (enumerate xs Q) else 0) ≤
      6*treeCap xs.length + 6 := by
    intro Q
    split_ifs
    · have a := treeSteps_le all d (enumerate xs Q)
      have b := fastTree_count all d (enumerate xs Q) (List.length_filter_le _ _)
      rw [binaryTree_eq] at a
      omega
    · omega
  unfold layerControl
  dsimp only
  rw [hps]
  generalize (meterPack xs d u (enumerate xs ((meterGrid xs d S m u L k M).1.1.1.1.2.filter
    (fun v => (runJobs xs (meterGrid xs d S m u L k M).1.1.1.1.2
      (meterGrid xs d S m u L k M).1.1.1.2 child).1 v =
        blank (meterGrid xs d S m u L k M).1.1.1.2)))).1.1 = Q
  have t := tr Q
  have hQ := Ratio.size_bound all Q
  generalize (if 1 < Q.card then treeSteps xs d (enumerate xs Q) else 0) = T at t ⊢
  generalize gridControl xs d S m u L k M = G at gc ⊢
  generalize room xs d m k Z = H at hn hk gc ⊢
  have big : 16 ≤ H := by omega
  have hX : xs.length ≤ H := by omega
  have hK : k ≤ H := by omega
  have j1 : jobsSteps xs.length k ≤ jobsSteps H H := by unfold jobsSteps; gcongr
  have j2 : heavySteps xs.length k ≤ heavySteps H H := by unfold heavySteps; gcongr
  have j3 : packSteps xs.length ≤ packSteps H := by unfold packSteps; gcongr
  have j4 : labelSteps xs.length k ≤ labelSteps H H := by unfold labelSteps; gcongr
  have j5 : joinSteps xs.length ≤ joinSteps H := by unfold joinSteps; gcongr
  have j6 : treeCap xs.length ≤ treeCap H := by unfold treeCap; gcongr
  have j7 : xs.length*(Q.card+3) ≤ H*(H+3) := by gcongr; omega
  have h1 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ' H 4]; exact Nat.mul_le_mul_right _ big
  have h5 : 16*H^5 ≤ H^6 := by rw [pow_succ' H 5]; exact Nat.mul_le_mul_right _ big
  have h6 : 16*H^6 ≤ H^7 := by rw [pow_succ' H 6]; exact Nat.mul_le_mul_right _ big
  have poly : jobsSteps H H + heavySteps H H + packSteps H + (H*(H+3)+1) +
      (6*treeCap H + 6) + 4 + labelSteps H H + joinSteps H + 8 + H^6 ≤ H^7 := by
    unfold jobsSteps heavySteps packSteps treeCap labelSteps joinSteps
    ring_nf
    linarith
  omega

#print axioms layerControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- One layer's control is at most the square of the reserve that traceExecute's fee
already prepays for that layer, whatever its unit count g. -/
theorem layerControl_fee {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (S : Finset V)
    (m u L k M Z g : ℕ) (child : Finset V → Result V) :
    layerControl xs d S m u L k M child ≤ (reserve xs.length g (room xs d m k Z))^2 := by
  have a := layerControl_le all d S m u L k M Z child
  obtain ⟨hn,-,-,-,-,-⟩ := room_bounds xs d m k Z
  refine a.trans ?_
  unfold reserve
  generalize room xs d m k Z = H at hn ⊢
  calc H^7 ≤ H^12 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (H^6)^2 := by ring
    _ ≤ (H^6 + (g+xs.length*xs.length)*H^4)^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2

#print axioms layerControl_fee
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- The distinct job sets of one indexed layer: the children it runs. -/
def layerSets (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) : List (Finset (Fin n)) :=
  let grid := indexedGrid xs get S m u L k M
  (distinctCount (jobs xs grid.1.1.1.1.2 grid.1.1.1.2)).1

/-- The heavy set of one indexed layer and its packing. -/
def layerHeavy (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) (child : Finset (Fin n) → Result (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let grid := indexedGrid xs get S m u L k M
  let U := grid.1.1.1.1.2
  let ps := grid.1.1.1.2
  let tab := runJobs xs U ps child
  let H := U.filter (fun v => tab.1 v = blank ps)
  (H,(indexedPack xs get u (enumerate xs H)).1.1)

/-- The tree the branch hands to the next level. -/
def layerTree (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  let qs := enumerate xs Q
  let ps := qs.product qs
  (sweep xs (meterSort (edgeProbe get) ps.length ps).1.1 ∅ id).1

/-- If the local control of a layer is at most the square of its fee, each child's control is
at most the square of its cost, and the next level's control is at most the square of its
cost, then the layer's whole control is at most the square of the layer's cost. -/
theorem layer_square (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (fee : ℕ → ℕ → ℕ) (ctrl cn : ℕ) (cc : Finset (Fin n) → ℕ)
    (hl : ∀ g c, ctrl ≤ (fee g c)^2) (hc : ∀ P, cc P ≤ (child P).2^2)
    (hn : cn ≤ (next (layerHeavy xs get S m u L k M child).1
      (enumerate xs (layerHeavy xs get S m u L k M child).2)
      (layerTree xs get (layerHeavy xs get S m u L k M child).2)).2^2) :
    ctrl + ((layerSets xs get S m u L k M).map cc).sum +
      (if 1 < (layerHeavy xs get S m u L k M child).2.card then cn else 0) ≤
    (indexedLayer xs get S m u L k M child next fee).1.2^2 := by
  have cost : (indexedLayer xs get S m u L k M child next fee).1.2 =
      fee (indexedLayer xs get S m u L k M child next fee).2.1
        (indexedGrid xs get S m u L k M).1.2 +
      ((layerSets xs get S m u L k M).map (fun P => (child P).2)).sum +
      (if 1 < (layerHeavy xs get S m u L k M child).2.card then
        (next (layerHeavy xs get S m u L k M child).1
          (enumerate xs (layerHeavy xs get S m u L k M child).2)
          (layerTree xs get (layerHeavy xs get S m u L k M child).2)).2 else 0) := by
    simp only [indexedLayer,layerHeavy,layerSets,layerTree,runJobs,indexedBranch,List.map_map,
      Function.comp_def]
    split_ifs <;> rfl
  have sum : ∀ Ls : List (Finset (Fin n)),
      (Ls.map cc).sum ≤ ((Ls.map (fun P => (child P).2)).sum)^2 := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons P Ls ih =>
      simp only [List.map_cons,List.sum_cons]
      have a := hc P
      have e : ((child P).2 + (Ls.map (fun P => (child P).2)).sum)^2 =
          (child P).2^2 + ((Ls.map (fun P => (child P).2)).sum)^2 +
            2*((child P).2*(Ls.map (fun P => (child P).2)).sum) := by ring
      omega
  have f := hl (indexedLayer xs get S m u L k M child next fee).2.1
    (indexedGrid xs get S m u L k M).1.2
  have s := sum (layerSets xs get S m u L k M)
  rw [cost]
  generalize fee (indexedLayer xs get S m u L k M child next fee).2.1
    (indexedGrid xs get S m u L k M).1.2 = F at f ⊢
  generalize ((layerSets xs get S m u L k M).map cc).sum = C at s ⊢
  generalize ((layerSets xs get S m u L k M).map (fun P => (child P).2)).sum = X at s ⊢
  generalize (next (layerHeavy xs get S m u L k M child).1
    (enumerate xs (layerHeavy xs get S m u L k M child).2)
    (layerTree xs get (layerHeavy xs get S m u L k M child).2)).2 = Y at hn ⊢
  split_ifs
  · have e : (F + X + Y)^2 = F^2 + X^2 + Y^2 + 2*(F*X + F*Y + X*Y) := by ring
    omega
  · have e : (F + X + 0)^2 = F^2 + X^2 + 2*(F*X) := by ring
    omega

#print axioms layer_square
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

/-- Control of indexedExecute along its own recursion: reading the matrix table and the
words, the layer's local control, the control of each distinct child, and, when the branch
runs, preparing the next query and the next level's control. -/
def executeControl (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 1
  | r+1, S, K, Z, w =>
    let p := scaleWord k Z
    let m := (count K Z).1
    let tab := meterMatrix xs w
    let d := fun i j => (tab.1 i j).1
    let u := thresholdWord B Z r
    let child := fun P => indexedExecute xs B k r P p.1.2.1 p.1.2.1 w
    let h := layerHeavy xs tab.1 S m p.1.1 p.1.2.1 k u.1 child
    let l := (enumerate xs h.2).toFinset.card
    let a := Mix.prepare xs w d (layerTree xs tab.1 h.2) l
    (5*(xs.length*xs.length+1) + 24) +
      layerControl xs (readMatrix xs w).1 S m p.1.1 p.1.2.1 k u.1 child +
      ((layerSets xs tab.1 S m p.1.1 p.1.2.1 k u.1).map
        (fun P => executeControl xs B k r P p.1.2.1 p.1.2.1 w)).sum +
      (if 1 < h.2.card then executeControl xs B k r h.1 l p.1.2.2 a.1 else 0)

theorem executeControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (B k s : ℕ)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    executeControl xs B k s S K Z w ≤ (indexedExecute xs B k s S K Z w).2^2 := by
  induction s generalizing S K Z w with
  | zero => simp [executeControl,indexedExecute]
  | succ r ih =>
    obtain ⟨hroom,-⟩ := measuredRoom_spec all w (count K Z).1 k Z
    obtain ⟨hn,-,-,-,-,-⟩ := room_bounds xs (readMatrix xs w).1 (count K Z).1 k Z
    dsimp only [executeControl,indexedExecute]
    apply layer_square
    · intro g c
      have lc := layerControl_fee all (readMatrix xs w).1 S (count K Z).1 (scaleWord k Z).1.1
        (scaleWord k Z).1.2.1 k (thresholdWord B Z r).1 Z g
        (fun P => indexedExecute xs B k r P (scaleWord k Z).1.2.1 (scaleWord k Z).1.2.1 w)
      rw [hroom]
      generalize room xs (readMatrix xs w).1 (count K Z).1 k Z = H at hn lc ⊢
      have r6 : H ≤ reserve xs.length g H := by
        unfold reserve
        have := Nat.le_self_pow (by norm_num : 6 ≠ 0) H
        omega
      generalize reserve xs.length g H = R at lc r6 ⊢
      have big : R + (xs.length*xs.length+1) ≤ 1 + xs.length*xs.length + (count K Z).1 +
          k*(2*k) + g + (thresholdWord B Z r).2 + (scaleWord k Z).2 + c + R +
          (meterMatrix xs w).2 := by omega
      have sq := Nat.pow_le_pow_left big 2
      have e : (R + (xs.length*xs.length+1))^2 =
          R^2 + 2*R*(xs.length*xs.length+1) + (xs.length*xs.length+1)^2 := by ring
      have m : 32*(xs.length*xs.length+1) ≤ 2*R*(xs.length*xs.length+1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro P
      exact ih P _ _ _
    · exact (ih _ _ _ _).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)

#print axioms executeControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix

/-- Control of indexedFinish: the start word and the executed recursion. -/
def finishControl {n : ℕ} (xs : List (Fin n)) (B r : ℕ) (read : Query (Fin n)) : ℕ :=
  let p := startWord xs.length r
  executeControl xs B p.1.1 r xs.toFinset 1 p.1.2 read + 4

/-- Control of Mix.zero on n vertices: build and sum the matrix table, tabulate one first
scan per vertex, each walking at most n rows. -/
def zeroControl (n : ℕ) : ℕ := 3*(n*n+1) + 4*(n+1) + n*(n+1) + 4

/-- Control of indexedDispatch, following the same search result and branches. -/
def dispatchControl {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ℕ :=
  let z := searchDB db r h n le_rfl
  match z.1 with
  | none => 2
  | some a =>
    if n = 0 then 2
    else
      let xs := List.finRange n
      (if a.B = 0 then zeroControl n else finishControl xs a.B r a.read) + 4

/-- Control of indexedRun: reload, dispatch and the final product. -/
def runControl {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : ℕ :=
  let db := reload G r
  @dispatchControl n (binaryEq n) db.1 r (reload_aligned G r) + 4

theorem runControl_le {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    runControl G r ≤ (indexedRun G r).2^2 + zeroControl n + 12 := by
  have fin : ∀ (B : ℕ) (rd : Query (Fin n)), finishControl (List.finRange n) B r rd ≤
      (indexedFinish (List.finRange n) B r rd).2^2 + 4 := by
    intro B rd
    unfold finishControl indexedFinish
    dsimp only
    have e := executeControl_le (List.mem_finRange) B (startWord (List.finRange n).length r).1.1 r
      (List.finRange n).toFinset 1 (startWord (List.finRange n).length r).1.2 rd
    have g := Nat.pow_le_pow_left (Nat.le_add_right (indexedExecute (List.finRange n) B
      (startWord (List.finRange n).length r).1.1 r (List.finRange n).toFinset 1
      (startWord (List.finRange n).length r).1.2 rd).2 (startWord (List.finRange n).length r).2) 2
    omega
  have disp : ∀ (inst : DecidableEq (Fin n)) (db : List (Read.Block n)) (h : aligned db r),
      @dispatchControl n inst db r h ≤ (@indexedDispatch n inst db r h).2^2 + zeroControl n + 8 := by
    intro inst db h
    unfold dispatchControl indexedDispatch
    generalize searchDB db r h n le_rfl = z
    rcases z with ⟨_ | a,c⟩
    · dsimp only
      omega
    · dsimp only
      split_ifs with h0 hB
      · omega
      · omega
      · have e := fin a.B a.read
        have g := Nat.pow_le_pow_left (Nat.le_add_left (indexedFinish (List.finRange n) a.B r a.read).2 c) 2
        dsimp only
        omega
  have d := disp (binaryEq n) (reload G r).1 (reload_aligned G r)
  unfold runControl indexedRun
  dsimp only
  have v : 1 ≤ vertexFee n + 2*n.size := by unfold vertexFee; omega
  have w : (@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 ≤
      ((@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 + (reload G r).2) *
        (vertexFee n + 2*n.size) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ v)
  have g := Nat.pow_le_pow_left w 2
  omega

#print axioms runControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

/-- The mixed counter plus the specified control formula. Relating that formula to all
implementation events and bounding the remaining memory accesses are separate obligations. -/
theorem full_bit_control {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := indexedRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((a.2 + runControl G r : ℕ) : ℝ) ≤ 3 * ((n : ℝ)^(1600720/δ))^2) := by
  have hA : ∀ r, runControl G r ≤ 2 * (binaryWork G r)^2 := by
    intro r
    have c := runControl_le G r
    rw [indexedRun_eq] at c
    have s : 64*(n+1) ≤ binaryWork G r := by
      unfold binaryWork seedFee
      have : 1 ≤ 16*(cellCap n r+11)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : 16*(n+1) ≤ (n+1)*(16*(cellCap n r+11)^3) := by
        have : 16 ≤ 16*(cellCap n r+11)^3 := by
          have := Nat.one_le_pow 3 (cellCap n r+11) (by omega)
          omega
        nlinarith
      omega
    have b : (binaryRun G r).2 ≤ binaryWork G r := by unfold binaryWork; omega
    have b2 := Nat.pow_le_pow_left b 2
    have s2 := Nat.pow_le_pow_left s 2
    have z : zeroControl n + 12 ≤ (64*(n+1))^2 := by unfold zeroControl; nlinarith
    omega
  dsimp only
  obtain ⟨h1,h2⟩ := indexed_bit_shape G ε he q (runControl G) 2 2 (by norm_num) hA
  refine ⟨h1,fun hn => (h2 hn).trans (le_of_eq ?_)⟩
  norm_num

#print axioms full_bit_control
end CorrelationClustering.Astra.Exec.Bits.Radial
