import CorrelationClustering.AstraDeviceChoiceChild

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem sheet_feed (xs : List Tape) (t : Tape) :
    xs.length + t.length ≤ (rawFeed xs t).length := by
  unfold rawFeed
  induction xs with
  | nil => simp [seriesFeed]
  | cons x xs ih =>
    rw [seriesFeed,List.length_cons,List.length_cons,protect_length]
    omega

structure ChildSheet where
  L : ℕ
  masks : List Tape
  tail : Tape

def sheetRow (a : NodeTask) (L : ℕ) (bs : Tape) :=
  localRaw a.k L L bs (stretchRows a.qs)

def sheetData (a : NodeTask) (b : ChildSheet) :=
  rawFeed (b.masks.map (sheetRow a b.L)).reverse (protect (scaleTape a.Z) b.tail)

def sheetValid (a : NodeTask) (b : ChildSheet) :=
  b.L ≤ 524288 * nodeCap a ^ 2 ∧
  (∀ bs ∈ b.masks, bs.length = a.bs.length) ∧
  sheetData a b = (UnitBox.wireSplit a.t).2

theorem sheet_size (a : NodeTask) (b : ChildSheet) (h : hasMatrix a) (ok : sheetValid a b) :
    b.masks.length + b.tail.length ≤ nodeCap a := by
  have g := sheet_feed (b.masks.map (sheetRow a b.L)).reverse (protect (scaleTape a.Z) b.tail)
  have e := ok.2.2
  unfold sheetData at e
  rw [e,List.length_reverse,List.length_map,protect_length] at g
  have p := congrArg List.length h
  rw [reply_pair,protect_length] at p
  unfold nodeCap bundleCap
  omega

theorem sheet_scale (a : NodeTask) (hk : a.k = rounds a.bs.length) :
    (scaleWord a.k a.Z).1.2.1 ≤ 524288 * nodeCap a ^ 2 := by
  have h := Nat.log_le_self 2 a.bs.length
  have k : a.k ≤ nodeCap a := by
    rw [hk,rounds,Nat.log2_eq_log_two]
    unfold nodeCap bundleCap denseCap flagCap
    omega
  have z : a.Z ≤ nodeCap a := by
    unfold nodeCap bundleCap denseCap flagCap
    omega
  rw [scaleWord_eq]
  change 524288*a.k*a.Z ≤ _
  rw [Nat.mul_assoc,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul k z)

def sheetTail (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n))) :=
  let masks := ds.map (childMaskAt read B r L)
  let blocks := seriesAux (fun S => protect (siblingArgs read B r L L S).1) ds []
  maskStream masks.reverse (protect (protect blocks []) [])

theorem sheet_suffix (read : Query (Fin n)) (S : Finset (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (a : NodeTask)
    (hk : a.k = (startWord n r).1.1) (hz : a.Z = Z) (hl : L = (scaleWord a.k a.Z).1.2.1)
    (hs : a.bs = packedMask S) (hq : a.qs = denseRows read)
    (ht : a.t = suffixRest read B r Z L ds) :
    ∃ b, sheetValid a b := by
  refine ⟨⟨L,ds.map packedMask,sheetTail read B r L ds⟩,?_,?_,?_⟩
  · have eq : a.k = rounds a.bs.length := by simp [hs,hk,packedMask,(startWord_spec n r).1]
    exact hl.le.trans (sheet_scale a eq)
  · intro bs h
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp h
    simp [hs,packedMask]
  · have eq : (ds.map packedMask).map (sheetRow a L) = ds.map (childTableAt read B r L) := by
      simp only [List.map_map,sheetRow,hk,hq,Function.comp_def]
      exact List.map_congr_left (fun x _ => choice_child read x B r L)
    dsimp only [sheetData]
    rw [eq,hz,ht,suffixRest,← reply_pair (matrixInput read),UnitBox.wire_split]
    rfl

#print axioms sheet_feed
#print axioms sheet_size
#print axioms sheet_scale
#print axioms sheet_suffix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
