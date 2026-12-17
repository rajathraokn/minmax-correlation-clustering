import CorrelationClustering.AstraDeviceCraftRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

abbrev RowBlock := Tape × List Tape

def blockFeed (b : RowBlock) (z : Tape) :=
  true::rawRows b.2 (false::protect b.1.reverse z)

def blockOutput (b : RowBlock) (y a : Tape) :=
  true::(b.1 ++ protect (closeWords b.2 y) a)

def blockTime (b : RowBlock) (y : Tape) :=
  6*y.length+3+wordTime b.2+(2*b.1.length+2)

theorem craft_item (b : RowBlock) (y a t z v : Tape) :
    drive craft (blockTime b y) (.next,a,protect y.reverse t,blockFeed b z,v) =
      some (.next,blockOutput b y a,protect y.reverse t,z,v) := by
  let s := false::protect b.1.reverse z
  have g := craft_tail y a t (rawRows b.2 s) v
  have r := craft_rows b.2 y a (protect y.reverse t) s v
  have h := craft_mask b.1.reverse (protect (closeWords b.2 y) a) (protect y.reverse t) z v
  rw [List.reverse_reverse,List.length_reverse] at h
  unfold blockTime blockFeed
  rw [Nat.add_assoc (6*y.length+3),drive_join _ g,drive_join _ r]
  exact h

#print axioms craft_item
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def blocksFeed : List RowBlock → Tape → Tape
  | [], z => z
  | b::bs, z => blocksFeed bs (blockFeed b z)

def blocksOut : List RowBlock → Tape → Tape → Tape
  | [], _, a => false::a
  | b::bs, y, a => blockOutput b y (blocksOut bs y a)

def blocksTime (bs : List RowBlock) (y : Tape) := (bs.map fun b => blockTime b y).sum

theorem craft_list (bs : List RowBlock) (y a t z v : Tape) :
    drive craft (blocksTime bs y) (.next,false::a,protect y.reverse t,blocksFeed bs z,v) =
      some (.next,blocksOut bs y a,protect y.reverse t,z,v) := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [show blocksTime (b::bs) y = blocksTime bs y + blockTime b y by
      simp only [blocksTime,List.map_cons,List.sum_cons,add_comm],blocksFeed,
      drive_join _ (ih (blockFeed b z))]
    exact craft_item b _ _ _ _ _

#print axioms craft_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def craftTime (bs : List RowBlock) (y : Tape) := blocksTime bs y + 2*y.length+3

theorem craft_run (bs : List RowBlock) (y a t z v : Tape) :
    Stops craft (.start,a,protect y.reverse t,blocksFeed bs (false::z),v)
      (.done,blocksOut bs y a,t,z,v) (craftTime bs y) := by
  have h := craft_clear y.reverse (blocksOut bs y a) t z v
  rw [List.length_reverse] at h
  have g := craft_list bs y a t (false::z) v
  refine ⟨?_,rfl⟩
  rw [show craftTime bs y = (blocksTime bs y+(2*y.length+2))+1 by unfold craftTime; omega]
  exact (drive_join _ g (2*y.length+2)).trans h.1

#print axioms craft_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
