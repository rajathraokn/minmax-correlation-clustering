import CorrelationClustering.AstraDeviceWeaveRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev SiblingWords := List (Tape × Tape)

def siblingWords (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n))) : SiblingWords :=
  ds.map fun S => (packedMask S,passRaw (siblingGrid read B r L L S).2)

def weaveBlock (p : Tape × Tape) := protect p.1 (protect p.2.reverse [])

def weaveBlocks (ps : SiblingWords) :=
  seriesAux (fun p => protect (weaveBlock p)) ps []

theorem weave_blocks (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n))) :
    weaveBlocks (siblingWords read B r L ds) =
      seriesAux (fun S => protect (siblingArgs read B r L L S).1) ds [] := by
  unfold weaveBlocks siblingWords
  induction ds with
  | nil => rfl
  | cons S ds ih =>
    rw [List.map_cons,seriesAux,seriesAux,ih]
    rfl

def weaveSheet (L : ℕ) (ps : SiblingWords) : ChildSheet :=
  ⟨L,ps.map Prod.fst,protect (protect (weaveBlocks ps) []) []⟩

theorem weave_size (ps : SiblingWords) :
    (ps.map (fun p => 8*p.1.length + 2*p.2.length + 4)).sum ≤
      (protect (protect (weaveBlocks ps) []) []).length := by
  simp only [protect_length,List.length_nil]
  unfold weaveBlocks
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,seriesAux,protect_length,weaveBlock,protect_length,
      protect_length,List.length_reverse,List.length_nil]
    omega

def weaveFull (a : NodeTask) (L : ℕ) (ps : SiblingWords) : ChildSheet :=
  let b := weaveSheet L ps
  let ys := b.masks.map (fun bs => localRemain a.k L L bs (stretchRows a.qs))
  { b with tail := rawFeed ys.reverse b.tail }

theorem weave_tail (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n)))
    (a : NodeTask) (hk : a.k = (startWord n r).1.1) (hq : a.qs = denseRows read) :
    weaveFull a L (siblingWords read B r L ds) =
      ⟨L,ds.map packedMask,sheetTail read B r L ds⟩ := by
  have ms : (siblingWords read B r L ds).map Prod.fst = ds.map packedMask := by
    simp [siblingWords,Function.comp_def]
  have e : (ds.map packedMask).map (fun bs => localRemain a.k L L bs (stretchRows a.qs)) =
      (ds.map (childMaskAt read B r L)).map packedMask := by
    simp only [List.map_map,hk,hq,Function.comp_def]
    exact List.map_congr_left (fun S _ => gate_child read S B r L)
  dsimp only [weaveFull,weaveSheet,sheetTail]
  rw [ms,e,weave_blocks,← List.map_reverse]
  congr 1
  generalize (ds.map (childMaskAt read B r L)).reverse = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold rawFeed maskStream at *
    rw [List.map_cons,seriesFeed,seriesFeed,ih]

#print axioms weave_blocks
#print axioms weave_size
#print axioms weave_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
