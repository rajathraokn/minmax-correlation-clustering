import CorrelationClustering.AstraDevicePassCraftRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def passItemTime (b : RowBlock) (y : Tape) :=
  6*y.length+3+wordTime b.2+(3*b.1.length+2)

theorem pass_craft_item (b : RowBlock) (y a t z v : Tape) :
    drive passCraft (passItemTime b y) (.next,a,protect y.reverse t,blockFeed b z,v) =
      some (.next,true::protect b.1 (protect (closeWords b.2 y) a),protect y.reverse t,z,v) := by
  let s := false::protect b.1.reverse z
  have g := pass_craft_tail y a t (rawRows b.2 s) v
  have r := pass_craft_rows b.2 y a (protect y.reverse t) s v
  have h := pass_craft_mask b.1.reverse (false::protect (closeWords b.2 y) a)
    (protect y.reverse t) z v
  rw [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at h
  unfold passItemTime blockFeed
  rw [Nat.add_assoc (6*y.length+3),drive_join _ g,drive_join _ r]
  exact h

#print axioms pass_craft_item
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passListTime (ps : List (GridPass n)) :=
  ((passBlocks ps).map fun b => passItemTime b (passTail n)).sum

theorem pass_craft_list (ps : List (GridPass n)) (a t z v : Tape) :
    drive passCraft (passListTime ps)
      (.next,false::a,protect (passTail n).reverse t,blocksFeed (passBlocks ps) z,v) =
      some (.next,seriesFeed centreEnc ps a,protect (passTail n).reverse t,z,v) := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    let b : RowBlock := (packedMask p.2,p.1.val.rows.map (wireRow id))
    rw [show passListTime (p::ps) = passListTime ps + passItemTime b (passTail n) by
      simp only [passListTime,passBlocks,List.map_cons,List.sum_cons,add_comm,b],
      show passBlocks (p::ps) = b :: passBlocks ps from rfl,blocksFeed,
      drive_join _ (ih (blockFeed b z))]
    have h := pass_craft_item b (passTail n) (seriesFeed centreEnc ps a) t z v
    unfold b passTail at h
    rw [close_wires,List.append_nil] at h
    exact h

#print axioms pass_craft_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passWriter := exchangeTable (mirrorTable (exchangeTable passCraft))
def passWriterCost (ps : List (GridPass n)) := passListTime ps + (2*(passTail n).length+2)

theorem pass_writer (ps : List (GridPass n)) (a t z v : Tape) :
    Stops passWriter (.next,protect (passTail n).reverse t,false::a,
      blocksFeed (passBlocks ps) (false::z),v)
      (.done,t,seriesFeed centreEnc ps a,z,v) (passWriterCost ps) := by
  have h := pass_craft_clear (passTail n).reverse (seriesFeed centreEnc ps a) t z v
  rw [List.length_reverse] at h
  have g := pass_craft_list ps a t (false::z) v
  have f : Stops passCraft (.next,false::a,protect (passTail n).reverse t,
      blocksFeed (passBlocks ps) (false::z),v)
      (.done,seriesFeed centreEnc ps a,t,z,v) (passWriterCost ps) :=
    ⟨(drive_join _ g (2*(passTail n).length+2)).trans h.1,rfl⟩
  exact exchange_run (mirror_stops (exchange_run f))

#print axioms pass_writer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
