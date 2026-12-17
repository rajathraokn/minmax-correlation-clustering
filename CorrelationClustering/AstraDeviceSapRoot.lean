import CorrelationClustering.AstraDeviceShootRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sapWidth (n r : ℕ) := 8 + (19+2*n)*r + (1+n)*2

theorem sap_width (hn : 0 < n) {i r Z : ℕ} (p : ScaleAt n r i Z) (hi : i ≤ r) :
    (128*Z).size ≤ sapWidth n r := by
  have a : n ≤ 2^n := Nat.lt_two_pow_self.le
  have f : 524288*n^2 ≤ 2^(19+2*n) := by
    rw [pow_add,mul_comm 2 n,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2)
  have g : 2*n ≤ 2^(1+n) := by rw [pow_add,pow_one]; exact Nat.mul_le_mul_left _ a
  apply Nat.size_le.mpr
  rw [sapWidth,pow_add,pow_add,pow_mul,pow_mul 2 (1+n)]
  have l := (scale_bound hn p).trans (Nat.mul_le_mul
    ((Nat.pow_le_pow_left f i).trans (Nat.pow_le_pow_right (by positivity) hi))
    (Nat.pow_le_pow_left g 2))
  rw [mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 128 l)
    (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

structure Sap (n : ℕ) where
  src : Query (Fin n)
  dst : Query (Fin n)
  via : Option (Finset (Fin n) × ℕ × ℕ)

def sapSame (w : Query (Fin n)) : Sap n := ⟨w,w,none⟩

def sapTree (B k : ℕ) : ℕ → Finset (Fin n) → ℕ → ℕ → Sap n → List (Sap n)
  | 0, _, _, _, a => [a]
  | s+1, S, K, Z, a =>
    let w := a.dst
    let xs := List.finRange n
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let M := (thresholdWord B Z s).1
    let child := fun P => indexedExecute xs B k s P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    a :: (((layerSets xs get S m p.1 p.2.1 k M).map
      (fun P => sapTree B k s P p.2.1 p.2.1 (sapSame w))).flatten ++
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        let v := (Mix.prepare xs w (fun i j => (get i j).1) tree l).1
        sapTree B k s h.1 l p.2.2 ⟨w,v,some (h.1,p.1,l)⟩
       else []))

set_option maxHeartbeats 1500000 in
theorem sap_tree (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :
    (sapTree B k s S K Z a).length ≤ 1 * (indexedExecute (List.finRange n) B k s S K Z a.dst).2 := by
  induction s generalizing S K Z a with
  | zero => simp [sapTree,indexedExecute]
  | succ s ih =>
    rw [sapTree,indexedExecute,List.length_cons,List.length_append,List.length_flatten,
      List.map_map,Nat.add_comm _ 1,← Nat.add_assoc]
    simp only [Function.comp_def,apply_ite List.length,List.length_nil]
    apply layer_scale
    · intro g c
      rw [one_mul]
      omega
    · intro P
      exact ih P _ _ (sapSame a.dst)
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      exact ih _ _ _ ⟨_,_,some (_,_,_)⟩

def sapData (r : ℕ) (w : Query (Fin n)) := List.ofFn (canopyChart r w)

def SapOK (r : ℕ) (a : Sap n) : Prop :=
  Canopy r (canopyBits n r) a.src ∧ Canopy r (canopyBits n r) a.dst ∧
  match a.via with
  | none => a.dst = a.src
  | some (H,u,l) => u.size ≤ sapWidth n r ∧ l ≤ n ∧
      shootChild r u l (packedMask H) (sapData r a.src) = sapData r a.dst

theorem sap_hold (r : ℕ) (w : Query (Fin n)) (hw : Canopy r (canopyBits n r) w) :
    SapOK r (sapSame w) := by
  exact ⟨hw,hw,rfl⟩

theorem sap_mix (r : ℕ) (w : Query (Fin n)) (hw : Canopy r (canopyBits n r) w)
    (H : Finset (Fin n)) (u l : ℕ) (hu : u.size ≤ sapWidth n r) (hl : l ≤ n) :
    let xs := List.finRange n
    let get := (meterMatrix xs w).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let tree := layerTree xs get Q
    let v := (Mix.prepare xs w (fun i j => (get i j).1) tree l).1
    Canopy r (canopyBits n r) v → SapOK r ⟨w,v,some (H,u,l)⟩ := by
  intro xs get Q tree v hv
  refine ⟨hw,hv,hu,hl,?_⟩
  have e := shoot_prepare r _ w hw H u l
  have g : (tapeTree xs get Q).1 = tree := (tapeTree_spec (by simp [xs]) get Q).1
  unfold sapData
  rw [e,g]

def sapBits (n r i : ℕ) := canopyStep n ^ i * canopyBase n r

theorem sap_step (r i : ℕ) (w : Query (Fin n)) (hw : Canopy r (sapBits n r i) w)
    (F : Finset (Sym2 (Fin n))) (l : ℕ) (hl : l ≤ n) :
    let xs := List.finRange n
    let get := (meterMatrix xs w).1
    Canopy r (sapBits n r (i+1)) (Mix.prepare xs w (fun a b => (get a b).1) F l).1 := by
  have pos : 0 < canopyStep n := by unfold canopyStep; positivity
  have hb : n < sapBits n r i := (show n < canopyBase n r by unfold canopyBase; omega).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))
  rw [show sapBits n r (i+1) = canopyStep n * sapBits n r i by
    unfold sapBits; rw [pow_succ',mul_assoc]]
  exact canopy_prepare r _ w hw hb F l hl

set_option maxHeartbeats 1500000 in
theorem sap_valid (hn : 0 < n) (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n)
    (i : ℕ) (hi : i+s = r) (p : ScaleAt n r i Z) (ok : SapOK r a)
    (hw : Canopy r (sapBits n r i) a.dst) :
    ∀ t ∈ sapTree B (rounds n) s S K Z a, SapOK r t := by
  have pos : 0 < canopyStep n := by unfold canopyStep; positivity
  induction s generalizing S K Z a i with
  | zero => simpa only [sapTree,List.mem_singleton,forall_eq] using ok
  | succ s ih =>
    rw [sapTree]
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · exact h.symm ▸ ok
    rcases List.mem_append.mp h with h | h
    · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
      obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
      have hw' : Canopy r (sapBits n r (i+1)) a.dst := canopy_mono hw
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.le_succ i)))
      have q : ScaleAt n r (i+1) (scaleWord (rounds n) Z).1.2.1 := by
        rw [scaleWord_eq]
        exact .left p
      exact ih P _ _ (sapSame a.dst) (i+1) (by omega) q (sap_hold r _ ok.2.1) hw' t mem
    · split at h
      · have q : ScaleAt n r (i+1) (scaleWord (rounds n) Z).1.2.2 := by
          rw [scaleWord_eq]
          exact .right p
        have u : (scaleWord (rounds n) Z).1.1.size ≤ sapWidth n r := by
          rw [scaleWord_eq]
          exact sap_width hn p (by omega)
        refine ih _ _ _ _ (i+1) (by omega) q ?_ ?_ t h
        · apply sap_mix r a.dst ok.2.1 _ _ _ u ((Finset.card_le_univ _).trans (by simp))
          apply canopy_mono (sap_step r i a.dst hw _ _ ((Finset.card_le_univ _).trans (by simp)))
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))
        · exact sap_step r i a.dst hw _ _ ((Finset.card_le_univ _).trans (by simp))
      · simp at h

def sapDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => []
  | some a =>
    if n = 0 then [] else if a.B = 0 then [] else
    sapTree a.B (startWord n r).1.1 r (rootSet n) 1 (startWord n r).1.2 (sapSame a.read)

theorem sap_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :
    (sapDispatch db r h).length ≤ (indexedDispatch db r h).2 ∧
    ∀ a ∈ sapDispatch db r h, SapOK r a := by
  dsimp only [sapDispatch,indexedDispatch]
  cases hit : (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hn,hz,if_false,indexedFinish,List.length_finRange]
    constructor
    · apply (sap_tree _ _ _ _ _ _ _).trans
      rw [one_mul]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
    · rw [(startWord_spec n r).1]
      have hw := (canopy_search db r h n le_rfl a hit).2
      have pos : 0 < canopyStep n := by unfold canopyStep; positivity
      have ok : Canopy r (canopyBits n r) a.read :=
        canopy_mono hw (Nat.le_mul_of_pos_left _ (by positivity))
      apply sap_valid (by omega) _ r _ _ _ _ _ 0 (by omega) .start (sap_hold _ _ ok)
      simpa only [sapSame,sapBits,pow_zero,one_mul] using hw

def sapRun (G : SignedGraph (Fin n)) (r : ℕ) :=
  @sapDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem sap_run (G : SignedGraph (Fin n)) (r : ℕ) :
    (sapRun G r).length ≤ binaryWork G r ∧ ∀ a ∈ sapRun G r, SapOK r a := by
  obtain ⟨le,ok⟩ := @sap_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  refine ⟨?_,ok⟩
  have h : (sapRun G r).length ≤ (indexedRun G r).2 :=
    le.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega)))
  rw [indexedRun_eq] at h
  unfold binaryWork
  omega

theorem sap_room (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    n ≤ binaryWork G r ^ 2 ∧ r ≤ binaryWork G r ^ 2 ∧
    sapWidth n r ≤ 32 * binaryWork G r ^ 2 := by
  let c := Exec.cellCap n r
  have hn' : n ≤ c := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hr : r ≤ c := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by nlinarith : 2 ≤ n^2+1) r).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have big : c ≤ binaryWork G r := by
    apply le_trans _ (canopy_seed G r)
    change c ≤ 16*(c+11)^3
    nlinarith [Nat.zero_le (c^3)]
  have l := hn'.trans big
  have m := hr.trans big
  have g : binaryWork G r ≤ binaryWork G r ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨l.trans g,m.trans g,?_⟩
  unfold sapWidth
  nlinarith [Nat.mul_le_mul l m]

def sapWire (r : ℕ) (w : Query (Fin n)) := (UnitBox.wireRow (sapData r w)).length

theorem sap_wire (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (w : Query (Fin n))
    (hw : Canopy r (canopyBits n r) w) : sapWire r w ≤ binaryWork G r ^ 2 := by
  exact (canopy_wire r (canopyChart r w) (fun _ => (hw _).1)).trans (canopy_cap G r hn)

def sapInputSize (r : ℕ) (a : Sap n) :=
  sapWire r a.src + match a.via with
  | none => 1
  | some (_,u,l) => 16*n + 2*u.size + 8*r + 2*l.size + 7

theorem sap_input (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (a : Sap n)
    (ok : SapOK r a) : sapInputSize r a ≤ 100 * binaryWork G r ^ 2 := by
  obtain ⟨size,depth,cap⟩ := sap_room G r hn
  have base := sap_wire G r hn a.src ok.1
  have h := ok.2.2
  unfold sapInputSize
  cases e : a.via with
  | none => dsimp only; omega
  | some z =>
    obtain ⟨H,u,l⟩ := z
    rw [e] at h
    obtain ⟨hu,hl,_⟩ := h
    have le : l.size ≤ l := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only
    omega

def sapBill (P : Polynomial ℕ) (r : ℕ) (a : Sap n) :=
  sapInputSize r a + P.eval (sapInputSize r a) + sapWire r a.dst

def sapFactor (P : Polynomial ℕ) := 101 + P.eval 100

theorem sap_bill (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (a : Sap n)
    (ok : SapOK r a) : sapBill P r a ≤ sapFactor P * binaryWork G r ^ priceDegree P := by
  have pos : 1 ≤ binaryWork G r := by
    change 0 < binaryWork G r
    unfold binaryWork seedFee
    positivity
  have input := sap_input G r hn a ok
  have output := sap_wire G r hn _ ok.2.1
  have ticks := pricing_scale P input pos
  have i : binaryWork G r ^ 2 ≤ binaryWork G r ^ priceDegree P :=
    Nat.pow_le_pow_right pos (Nat.le_add_right _ _)
  have j : binaryWork G r ^ (2*P.natDegree) ≤ binaryWork G r ^ priceDegree P :=
    Nat.pow_le_pow_right pos (Nat.le_add_left _ _)
  have le := ticks.trans (Nat.mul_le_mul_left _ j)
  rw [sapBill,sapFactor,add_mul]
  omega

def sapCost (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((sapRun G r).map (sapBill P r)).sum

theorem sap_work (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    sapCost P G r ≤ sapFactor P * binaryWork G r ^ (priceDegree P + 1) := by
  let L := sapFactor P * binaryWork G r ^ priceDegree P
  have aux (ts : List (Sap n)) (ok : ∀ a ∈ ts, SapOK r a) :
      (ts.map (sapBill P r)).sum ≤ ts.length * L := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)))
        (sap_bill P G r hn a (ok a List.mem_cons_self))
  have g := sap_run G r
  apply (aux _ g.2).trans
  apply (Nat.mul_le_mul_right L g.1).trans
  unfold L
  rw [pow_succ]
  exact le_of_eq (by ring)

def sapDegree (P Q : Polynomial ℕ) := max (priceDegree P + 1) (priceDegree Q)

def sapConstant (P Q : Polynomial ℕ) := sapFactor P + canopyConstant Q

theorem sap_joint (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) {r : ℕ}
    (hn : 2 ≤ n) (hr : 4 ≤ r) :
    sapCost P G r + canopyCost Q G r ≤ sapConstant P Q * binaryWork G r ^ sapDegree P Q := by
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  rw [sapConstant,add_mul]
  exact Nat.add_le_add
    ((sap_work P G r hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _))))
    ((canopy_work Q G hn hr).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem sap_rate (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + sapCost P G r + canopyCost Q G r : ℕ) : ℝ) ≤
      (9 + (sapConstant P Q : ℝ)) * ((n : ℝ)^(1600720/δ))^(sapDegree P Q)) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then sapCost P G j + canopyCost Q G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ sapConstant P Q * (binaryWork G j)^sapDegree P Q := by
    unfold cost
    split
    · exact sap_joint P Q G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost (sapConstant P Q)
    (sapDegree P Q) ((Nat.le_add_right _ _).trans (le_max_right _ _)) cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  rw [Nat.add_assoc,← show cost r = sapCost P G r + canopyCost Q G r from if_pos hr]
  exact steps hn

theorem sap_pos (G : SignedGraph (Fin n)) (r : ℕ) {a : Sap n} (ha : a ∈ sapRun G r) :
    0 < n := by
  by_contra! h
  have hn : n = 0 := by omega
  unfold sapRun sapDispatch at ha
  split at ha <;> simp [hn] at ha

def SapLink (r : ℕ) (a : Sap n) (t : NodeTask) : Prop :=
  ∃ S B K Z, t = nodeTask a.dst S B r K Z ∧ B ≤ n ∧ K ≤ n+Z

def SapCover (r : ℕ) (ts : List (Sap n)) (jobs : List NodeTask) : Prop :=
  ∃ sub : List (Sap n), sub.Sublist ts ∧ List.Forall₂ (SapLink r) sub jobs

theorem sap_link (r : ℕ) {as bs : List (Sap n)} {xs ys : List NodeTask}
    (h : SapCover r as xs) (g : SapCover r bs ys) : SapCover r (as ++ bs) (xs ++ ys) := by
  obtain ⟨us,u,f⟩ := h
  obtain ⟨vs,v,k⟩ := g
  refine ⟨us ++ vs,u.append v,?_⟩
  clear u v
  induction f with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem sap_flat {α : Type} (r : ℕ) (ls : List α) (f : α → List (Sap n)) (g : α → List NodeTask)
    (h : ∀ a, SapCover r (f a) (g a)) :
    SapCover r (ls.map f).flatten (ls.map g).flatten := by
  induction ls with
  | nil => exact ⟨[],.refl _,.nil⟩
  | cons a ls ih =>
    rw [List.map_cons,List.map_cons,List.flatten_cons,List.flatten_cons]
    exact sap_link r (h a) ih

set_option maxHeartbeats 1500000 in
theorem sap_select (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n)
    (hb : B ≤ n) (hk : K ≤ n+Z) :
    SapCover r (sapTree B (startWord n r).1.1 s S K Z a) (taskTree B r s S K Z a.dst) := by
  induction s generalizing S K Z a with
  | zero => exact ⟨[],List.nil_sublist _,.nil⟩
  | succ s ih =>
    rw [taskTree,sapTree]
    by_cases h : s = 1
    · rw [if_pos h]
      refine ⟨[a],List.singleton_sublist.mpr List.mem_cons_self,.cons ?_ .nil⟩
      exact ⟨S,B,K,Z,rfl,hb,hk⟩
    · rw [if_neg h]
      suffices ∀ (ts : List (Sap n)) (xs : List NodeTask), SapCover r ts xs →
          SapCover r (a::ts) xs by
        apply this
        apply sap_link
        · apply sap_flat
          exact fun P => ih P _ _ (sapSame a.dst) (Nat.le_add_left _ _)
        · split
          · exact ih _ _ _ ⟨_,_,some (_,_,_)⟩ ((Finset.card_le_univ _).trans (by simp))
          · exact ⟨[],.refl _,.nil⟩
      rintro ts xs ⟨us,h,f⟩
      exact ⟨us,h.cons a,f⟩

theorem sap_cover (G : SignedGraph (Fin n)) (r : ℕ) :
    SapCover r (sapRun G r) (runTasks G r) := by
  suffices ∀ [DecidableEq (Fin n)] (db : List (Read.Block n)) (h : aligned db r),
      SapCover r (sapDispatch db r h) (dispatchTasks db r h) from
    @this (binaryEq n) (reload G r).1 (reload_aligned G r)
  intro inst db h
  have empty : SapCover (n := n) r [] [] := ⟨[],.refl _,.nil⟩
  unfold sapDispatch dispatchTasks
  cases hit : (searchDB db r h n le_rfl).1 with
  | none => exact empty
  | some a =>
    by_cases hn : n = 0
    · simpa only [hn,if_true] using empty
    by_cases hz : a.B = 0
    · simp only [hn,hz,if_false,if_true]
      exact empty
    simp only [hn,hz,if_false]
    exact sap_select a.B r r (rootSet n) 1 _ (sapSame a.read)
      (canopy_search db r h n le_rfl a hit).1 (by omega)

#print axioms sap_width
#print axioms sap_tree
#print axioms sap_hold
#print axioms sap_mix
#print axioms sap_step
#print axioms sap_valid
#print axioms sap_dispatch
#print axioms sap_run
#print axioms sap_room
#print axioms sap_wire
#print axioms sap_input
#print axioms sap_bill
#print axioms sap_work
#print axioms sap_joint
#print axioms sap_rate
#print axioms sap_pos
#print axioms sap_link
#print axioms sap_flat
#print axioms sap_select
#print axioms sap_cover
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
