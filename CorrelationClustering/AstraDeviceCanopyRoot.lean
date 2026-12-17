import CorrelationClustering.AstraDeviceBloomRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def Canopy (r b : ℕ) (w : Query (Fin n)) :=
  ∀ c : Col (Fin n), Width b (w c).1 ∧ (r < c.1.length → (w c).1 = 0)

def canopyBase (n r : ℕ) := bitBound n r + n + 1

theorem canopy_decode [DecidableEq (Fin n)] (r : ℕ) (p : Packet (List.finRange n) r)
    (w : Query (Fin n)) (e : values w = Exec.decode (bitBound n r) (unpack p)) :
    Canopy r (canopyBase n r) w := by
  intro c
  change Width (canopyBase n r) (values w c) ∧ (_ → values w c = 0)
  rw [e]
  constructor
  · obtain ⟨D,pos,cap,enc⟩ := decode_spec (bitBound n r) c.1.length (unpack p)
    exact ((enc c le_rfl).width pos cap).mono (by unfold canopyBase; omega)
  · intro h
    have miss : c ∉ (columns (List.finRange n) r).toFinset := by
      rw [List.mem_toFinset,columns_spec (fun i => List.mem_finRange i)]
      omega
    simpa only [List.length_finRange] using UnitBox.packet_outside r p c miss

theorem canopy_offer [DecidableEq (Fin n)] (r B : ℕ) (rs : List (Row (Fin n)))
    (cs : List (Col (Fin n))) (hc : cs = columns (List.finRange n) r)
    (a : Offer n r) (h : (offer r B rs cs hc).1 = some a) :
    a.B = B ∧ Canopy r (canopyBase n r) a.read := by
  let xs := List.finRange n
  subst cs
  let p := seedPacket xs r rs (recoveredKeys xs r (columns xs r) rfl) (recoveredKeys_eq _ rfl)
  have lane : p.2.1 = laneBits n r := by
    simp only [p,seedPacket,Bits.laneCode_eq,xs,List.length_finRange]
  have e := (loaded_ok (columns xs r) rfl p.1 _ lane).1
  have eq := (loadedTable_spec p.1).1
  have d := Exec.prepare_eq (fun i => List.mem_finRange i) p.1
  have val := e.trans ((congrArg Prepared.rat eq).trans d)
  simp only [xs,List.length_finRange] at val
  dsimp only [offer] at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl,canopy_decode r p.1 _ val⟩
  · contradiction

theorem canopy_search [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (alignedDB : aligned db r) (k : ℕ) (hk : k ≤ n) (a : Offer n r)
    (h : (searchDB db r alignedDB k hk).1 = some a) :
    a.B ≤ k ∧ Canopy r (canopyBase n r) a.read := by
  have base (i : ℕ) (hi : i ≤ n) (hit : (tryBudget db r alignedDB i hi).1 = some a) :
      a.B ≤ i ∧ Canopy r (canopyBase n r) a.read := by
    obtain ⟨e,ok⟩ := canopy_offer r i (slot db i).1.1 _ (alignedDB i hi) a hit
    exact ⟨e.le,ok⟩
  induction k with
  | zero => exact base 0 hk h
  | succ k ih =>
    rw [searchDB] at h
    cases hit : (searchDB db r alignedDB k (Nat.le_of_succ_le hk)).1 with
    | none =>
      rw [hit] at h
      exact base _ hk h
    | some b =>
      rw [hit] at h
      cases Option.some.inj h
      obtain ⟨le,ok⟩ := ih _ hit
      exact ⟨Nat.le_succ_of_le le,ok⟩

theorem canopy_inv (b : ℕ) (x : ℚ) (h : Width b x) : Width b x⁻¹ := by
  by_cases z : x = 0
  · simpa [z] using h
  · exact h.inv z

theorem canopy_prob (b : ℕ) (d : Fin n → Fin n → ℚ) (h : ∀ i j, Width b (d i j))
    (p : Sym2 (Fin n)) : Width b (Mix.prob d p).1 := by
  induction p using Sym2.ind with
  | h i j =>
    simp only [Mix.prob,Sym2.lift_mk,Mix.cell,minCell_eq,min_def]
    split <;> apply h

theorem canopy_fold (b : ℕ) (d : Fin n → Fin n → ℚ) (h : ∀ i j, Width b (d i j))
    (f : Sym2 (Fin n) → ℚ × ℕ) (ok : ∀ p, Width b (f p).1) (ps : List (Sym2 (Fin n))) :
    Width (ps.length*(2*b+1)) (Mix.fold d f ps).1 ∧
      ((∀ p, (f p).1 = 0) → (Mix.fold d f ps).1 = 0) := by
  induction ps with
  | nil => simp [Mix.fold,Width]
  | cons p ps ih =>
    simp only [Mix.fold,field_eq,Bool.false_eq_true,if_false,if_true,List.length_cons]
    constructor
    · rw [div_eq_mul_inv]
      exact (((ok p).mul (canopy_inv b _ (canopy_prob b d h p))).add ih.1).mono (le_of_eq (by ring))
    · intro z
      rw [z p,zero_div,ih.2 z,zero_add]

theorem canopy_edges (F : Finset (Sym2 (Fin n))) :
    (Mix.edges (List.finRange n) F).1.length ≤ n*n := by
  have le (ps : List (Sym2 (Fin n))) : (Mix.collect F ps).1.length ≤ ps.length := by
    induction ps with
    | nil => exact le_rfl
    | cons p ps ih =>
      rw [Mix.collect,List.length_cons]
      dsimp only
      split
      · rw [List.length_cons]; omega
      · omega
  unfold Mix.edges
  refine (le _).trans ?_
  have eq : ((List.finRange n).product (List.finRange n)).length =
      (List.finRange n).length * (List.finRange n).length := List.length_product _ _
  rw [List.length_map,eq,List.length_finRange]

def canopyStep (n : ℕ) := 3*(n*n+1)

theorem canopy_step (n b m : ℕ) (hb : n < b) (hm : m ≤ n*n) :
    b + m*(2*b+1) + 1 + b ≤ canopyStep n*b := by
  have em : m*(2*b+1) ≤ n*n*(3*b) := Nat.mul_le_mul hm (by omega)
  rw [show canopyStep n*b = n*n*(3*b)+3*b by unfold canopyStep; ring]
  omega

theorem canopy_prepare (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w) (hb : n < b)
    (F : Finset (Sym2 (Fin n))) (l : ℕ) (hl : l ≤ n) :
    let get := (meterMatrix (List.finRange n) w).1
    Canopy r (canopyStep n*b) (Mix.prepare (List.finRange n) w (fun i j => (get i j).1) F l).1 := by
  intro get
  let d := fun i j => (get i j).1
  have h : ∀ i j, Width b (d i j) := by
    have e := congrArg Prod.fst (meterMatrix_spec (List.finRange n) w).1
    rw [readMatrix_eq (fun i => List.mem_finRange i)] at e
    intro i j
    unfold d get
    rw [show ((meterMatrix (List.finRange n) w).1 i j).1 =
      distance (values w) i j from congrFun (congrFun e i) j]
    exact (hw ([],i,j,i,j)).1
  have num : Width b (l : ℚ) := by
    simpa using (Width.int (b := b) (z := l) (by simp; omega))
  rintro ⟨u,i,j,x,y⟩
  let f := fun p => w (u ++ [p],i,j,x,y)
  let ps := (Mix.edges (List.finRange n) F).1
  obtain ⟨cap,zero⟩ := canopy_fold b d h f (fun p => (hw _).1) ps
  obtain ⟨base,miss⟩ := hw (u,i,j,x,y)
  simp only [Mix.prepare,Mix.query,field_eq,Bool.false_eq_true,if_false,if_true]
  constructor
  · rw [div_eq_mul_inv]
    exact ((base.add cap).mul (canopy_inv b _ num)).mono (canopy_step n b _ hb (canopy_edges F))
  · intro hm
    have z := zero (fun p => (hw (u ++ [p],i,j,x,y)).2 (by simp; omega))
    change ((w (u,i,j,x,y)).1 + (Mix.fold d f ps).1) / (l : ℚ) = 0
    rw [miss hm,z,zero_add,zero_div]

theorem canopy_mono {r a b : ℕ} {w : Query (Fin n)} (h : Canopy r a w)
    (le : a ≤ b) : Canopy r b w := by
  intro c
  exact ⟨(h c).1.mono le,(h c).2⟩

set_option maxHeartbeats 1500000 in
theorem canopy_tree (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n))
    (b : ℕ) (hb : n < b) (hw : Canopy r b w) (hk : K ≤ n+Z) :
    ∀ a ∈ taskTree B r s S K Z w,
      ∃ v T J Y, a = nodeTask (n := n) v T B r J Y ∧ J ≤ n+Y ∧
        Canopy r (canopyStep n ^ s * b) v := by
  have pos : 0 < canopyStep n := by unfold canopyStep; positivity
  induction s generalizing S K Z w b with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      exact ⟨w,S,K,Z,ha,hk,canopy_mono hw (Nat.le_mul_of_pos_left _ (by positivity))⟩
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        obtain ⟨v,T,J,Y,e,k,g⟩ := ih P _ _ w b hb hw (Nat.le_add_left _ _) a mem
        exact ⟨v,T,J,Y,e,k,canopy_mono g (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right pos (Nat.le_succ s)))⟩
      · split at h
        · rw [pow_succ,mul_assoc]
          exact ih _ _ _ _ (canopyStep n*b) (hb.trans_le (Nat.le_mul_of_pos_left b pos))
            (canopy_prepare r b w hw hb _ _ ((Finset.card_le_univ _).trans (by simp)))
            ((Finset.card_le_univ _).trans (by simp)) a h
        · simp at h

def canopyBits (n r : ℕ) := canopyStep n ^ r * canopyBase n r

theorem canopy_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :
    ∀ a ∈ dispatchTasks db r h, ∃ w S B K Z,
      a = nodeTask (n := n) w S B r K Z ∧ B ≤ n ∧ K ≤ n+Z ∧ Canopy r (canopyBits n r) w := by
  unfold dispatchTasks
  cases hit : (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false]
    obtain ⟨le,ok⟩ := canopy_search db r h n le_rfl a hit
    intro t ht
    obtain ⟨v,T,J,Y,e,k,g⟩ := canopy_tree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read
      (canopyBase n r) (by unfold canopyBase; omega) ok (by omega) t ht
    exact ⟨v,T,a.B,J,Y,e,le,k,g⟩

def canopyChart (r : ℕ) (w : Query (Fin n)) (i : Fin (boxCols (List.finRange n) r).length) :=
  (w ((boxCols (List.finRange n) r).get i).1).1

theorem canopy_chart (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w) :
    slotQuery r (canopyChart r w) (fun c => (w c).2) = w := by
  funext c
  refine Prod.ext ?_ rfl
  change UnitBox.pointTable (List.finRange n) r (canopyChart r w) c = (w c).1
  unfold UnitBox.pointTable
  split
  next h =>
    let j : LP.Face.Vars (List.finRange n) r := ⟨c,h⟩
    have ht := List.idxOf_lt_length_iff.mpr (box_cols_all (List.finRange n) r j)
    exact congrArg (fun z : LP.Face.Vars (List.finRange n) r => (w z.1).1)
      (List.getElem_idxOf ht)
  next h =>
    rw [List.mem_toFinset,columns_spec (fun i => List.mem_finRange i)] at h
    exact ((hw c).2 (by omega)).symm

def CanopyPoint (n r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ) :=
  ∀ i, Width (canopyBits n r) (x i)

theorem canopy_supply (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ (x : Fin (boxCols (List.finRange n) r).length → ℚ),
      ∃ fee S B K Z, a = nodeTask (slotQuery r x fee) S B r K Z ∧ B ≤ n ∧
        K ≤ n+Z ∧ CanopyPoint n r x := by
  intro a ha
  obtain ⟨w,S,B,K,Z,e,le,k,ok⟩ :=
    @canopy_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r) a ha
  exact ⟨canopyChart r w,fun c => (w c).2,S,B,K,Z,by rw [canopy_chart r _ w ok,e],
    le,k,fun i => (ok _).1⟩

theorem canopy_length (n r : ℕ) :
    (boxCols (List.finRange n) r).length ≤ Exec.cellCap n r := by
  apply le_trans _ (show (columns (List.finRange n) r).length ≤ Exec.cellCap n r by
    simpa only [List.length_finRange,Exec.cellCap] using columns_bound (List.finRange n) r)
  unfold boxCols
  exact (List.dedup_sublist _).length_le.trans (by simp)

def canopyWire (n r : ℕ) := Exec.cellCap n r * (6*(canopyBits n r+1)+8)

theorem canopy_wire (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (ok : CanopyPoint n r x) :
    (UnitBox.wireRow (List.ofFn x)).length ≤ canopyWire n r := by
  have b : ∀ q ∈ List.ofFn x, digits q ≤ canopyBits n r+1 := by
    intro q h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact digits_le (ok i)
  apply (dense_wire _ _ b).trans
  rw [List.length_ofFn]
  exact Nat.mul_le_mul_right _ (canopy_length n r)

theorem canopy_seed (G : SignedGraph (Fin n)) (r : ℕ) :
    16*(Exec.cellCap n r+11)^3 ≤ binaryWork G r := by
  have b : 16*(Exec.cellCap n r+11)^3 ≤ seedFee n r :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  unfold binaryWork
  omega

theorem canopy_base (n r : ℕ) :
    canopyBase n r ≤ 16*(Exec.cellCap n r+11)^3 := by
  let c := Exec.cellCap n r
  have hn : n ≤ c := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have e : canopyBase n r =
      c*(c+(n*(n+2)+c*(n+8))+2*((n+3)*(n+1)))+n+1 := by
    unfold canopyBase bitBound c Exec.cellCap
    ring
  rw [e]
  change _ ≤ 16*(c+11)^3
  calc
    _ ≤ c*(c+(c*(c+2)+c*(c+8))+2*((c+3)*(c+1)))+c+1 := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (c^3)]

theorem canopy_power (n r : ℕ) (hn : 2 ≤ n) :
    canopyStep n ^ r ≤ Exec.cellCap n r ^ 2 := by
  have a : 3 ≤ n^2+1 := by nlinarith
  have l : 3^r ≤ (n^2+1)^r := Nat.pow_le_pow_left a _
  have g : (n^2+1)^r ≤ Exec.cellCap n r := Nat.le_mul_of_pos_right _ (by positivity)
  rw [canopyStep,mul_pow,← pow_two n,pow_two (Exec.cellCap n r)]
  exact Nat.mul_le_mul (l.trans g) g

theorem canopy_cap (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    canopyWire n r ≤ binaryWork G r ^ 2 := by
  let c := Exec.cellCap n r
  let h := 16*(c+11)^3
  have hc : canopyBits n r ≤ c^2*h :=
    Nat.mul_le_mul (canopy_power n r hn) (canopy_base n r)
  apply le_trans _ (Nat.pow_le_pow_left (canopy_seed G r) 2)
  change c * (6*(canopyBits n r+1)+8) ≤ h^2
  calc
    _ ≤ c * (6*(c^2*h+1)+8) := by gcongr
    _ ≤ h^2 := by
      unfold h
      nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^4),Nat.zero_le (c^5),Nat.zero_le (c^6)]

def canopyRoom (n r : ℕ) (a : NodeTask) :=
  2*87734246*a.D + 12*n + 10 + 2*canopyWire n r

theorem canopy_room (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (a : NodeTask)
    (h : nodeCut a ≤ sliceConstant*(binaryWork G r)^2) :
    canopyRoom n r a ≤ (2*87734246*sliceConstant+24)*(binaryWork G r)^2 := by
  have b : n+1 ≤ binaryWork G r :=
    (show n+1 ≤ canopyBase n r by unfold canopyBase; omega).trans
      ((canopy_base n r).trans (canopy_seed G r))
  have g : n+1 ≤ (binaryWork G r)^2 := b.trans (Nat.le_self_pow (by decide) _)
  have cut : a.D ≤ sliceConstant*(binaryWork G r)^2 :=
    (show a.D ≤ nodeCut a by unfold nodeCut; omega).trans h
  have k := Nat.mul_le_mul_left (2*87734246) cut
  have c := canopy_cap G r hn
  unfold canopyRoom
  rw [add_mul (2*87734246*sliceConstant),mul_assoc (2*87734246) sliceConstant]
  omega

def canopyPrice (P : Polynomial ℕ) (n r : ℕ) (a : NodeTask) :=
  93217639*a.D + P.eval (canopyRoom n r a)

def canopyFactor (P : Polynomial ℕ) :=
  93217639 + P.eval (2*87734246*sliceConstant+24)

theorem canopy_node (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (a : NodeTask) (pos : 0 < a.D) (h : nodeCut a ≤ sliceConstant*(binaryWork G r)^2) :
    canopyPrice P n r a ≤ nodeCut a*(canopyFactor P * (binaryWork G r)^(2*P.natDegree)) := by
  have cut : a.D ≤ nodeCut a := by unfold nodeCut; omega
  have hw : 1 ≤ binaryWork G r := by
    change 0 < binaryWork G r
    unfold binaryWork seedFee
    positivity
  have le := pricing_scale P (canopy_room G r hn a h) hw
  have one : 1 ≤ (binaryWork G r)^(2*P.natDegree) := Nat.pow_pos hw
  unfold canopyPrice canopyFactor
  rw [add_mul,mul_add]
  apply Nat.add_le_add
  · rw [← mul_assoc,mul_comm (nodeCut a)]
    exact (Nat.mul_le_mul_left _ cut).trans (Nat.le_mul_of_pos_right _ one)
  · exact le.trans (Nat.le_mul_of_pos_left _ (pos.trans_le cut))

theorem canopy_sum (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (xs : List NodeTask) (pos : ∀ a ∈ xs, 0 < a.D)
    (h : (xs.map nodeCut).sum ≤ sliceConstant*(binaryWork G r)^2) :
    (xs.map (canopyPrice P n r)).sum ≤
      (xs.map nodeCut).sum*(canopyFactor P * (binaryWork G r)^(2*P.natDegree)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons] at h
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (canopy_node P G r hn a (pos _ List.mem_cons_self) (by omega))
      (ih (fun b hb => pos b (List.mem_cons_of_mem _ hb)) (by omega))

def canopyCost (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((runTasks G r).map (canopyPrice P n r)).sum

def canopyConstant (P : Polynomial ℕ) := sliceConstant*canopyFactor P

set_option synthInstance.maxSize 24576 in
theorem canopy_work (P : Polynomial ℕ) (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n)
    (hr : 4 ≤ r) :
    canopyCost P G r ≤ canopyConstant P * (binaryWork G r)^priceDegree P := by
  have g := forest_run G r
  have h := g.1.le.trans (run_slice G hn hr)
  apply (canopy_sum P G r hn (runTasks G r) (fun a ha => (g.2 a ha).2) h).trans
  apply (Nat.mul_le_mul_right _ h).trans
  unfold canopyConstant priceDegree
  rw [pow_add]
  exact le_of_eq (by ring)

theorem canopy_rate (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + canopyCost P G r : ℕ) : ℝ) ≤
      (9 + (canopyConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then canopyCost P G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ canopyConstant P * (binaryWork G j)^priceDegree P := by
    unfold cost
    split
    · exact canopy_work P G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost (canopyConstant P)
    (priceDegree P) (Nat.le_add_right _ _) cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  rw [← show cost r = canopyCost P G r from if_pos hr]
  exact steps hn

theorem canopy_budget (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (B K Z : ℕ)
    (hb : B ≤ n) (ok : CanopyPoint n r x) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    let out := UnitBox.wirePair (UnitBox.pointWord B x) []
    nodeCap a ≤ 87734246*a.D →
      4*K.size+8*Z+8*n+5+out.length ≤ canopyRoom n r a := by
  intro a out le
  have b : B.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hb
  have c := canopy_wire r x ok
  have e : out.length = 4*B.size+2*(UnitBox.wireRow (List.ofFn x)).length+5 := by
    simp only [out,UnitBox.pointWord,reply_pair,protect_length,List.length_cons,
      List.length_nil,Nat.size_eq_bits_len]
    omega
  have hK : a.K = K := rfl
  have hZ : a.Z = Z := rfl
  unfold nodeCap bundleCap denseCap flagCap at le
  rw [hK,hZ] at le
  unfold canopyRoom
  omega

#print axioms canopy_decode
#print axioms canopy_offer
#print axioms canopy_search
#print axioms canopy_inv
#print axioms canopy_prob
#print axioms canopy_fold
#print axioms canopy_edges
#print axioms canopy_step
#print axioms canopy_prepare
#print axioms canopy_mono
#print axioms canopy_tree
#print axioms canopy_dispatch
#print axioms canopy_chart
#print axioms canopy_supply
#print axioms canopy_length
#print axioms canopy_wire
#print axioms canopy_seed
#print axioms canopy_base
#print axioms canopy_power
#print axioms canopy_cap
#print axioms canopy_room
#print axioms canopy_node
#print axioms canopy_sum
#print axioms canopy_work
#print axioms canopy_rate
#print axioms canopy_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
