import CorrelationClustering.AstraDeviceCraftRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_lengths (xs : List Tape) (y z : Tape) :
    (rawRows xs z).length ≤ wordTime xs + z.length ∧
    wordTime xs + 3*y.length = 3*(closeWords xs y).length := by
  induction xs generalizing z with
  | nil => simp [rawRows,closeWords,wordTime]
  | cons x xs ih =>
    obtain ⟨le,eq⟩ := ih (true::protect x.reverse z)
    rw [List.length_cons,protect_length,List.length_reverse] at le
    rw [rawRows,closeWords,List.length_cons,List.length_append,
      show wordTime (x::xs) = 3*x.length+3+wordTime xs by simp [wordTime]]
    constructor <;> omega

#print axioms craft_lengths
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_bounds (bs : List RowBlock) (y a z : Tape) :
    (blocksFeed bs z).length ≤ blocksTime bs y+z.length ∧
    blocksTime bs y + 3*a.length+3 ≤ 3*(blocksOut bs y a).length := by
  induction bs generalizing z with
  | nil => simp [blocksFeed,blocksOut,blocksTime]; omega
  | cons b bs ih =>
    obtain ⟨le,charge⟩ := ih (blockFeed b z)
    obtain ⟨l,e⟩ := craft_lengths b.2 y (false::protect b.1.reverse z)
    rw [List.length_cons,protect_length,List.length_reverse] at l
    rw [blockFeed,List.length_cons] at le
    rw [blocksFeed,blockFeed,blocksOut,blockOutput,List.length_cons,List.length_append,protect_length,
      show blocksTime (b::bs) y = blockTime b y+blocksTime bs y by simp [blocksTime],blockTime]
    constructor <;> omega

#print axioms craft_bounds
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_bill (bs : List RowBlock) (y a t z : Tape) :
    (protect y.reverse t).length + (blocksFeed bs (false::z)).length ≤
        craftTime bs y + t.length + z.length ∧
    craftTime bs y + 3*a.length ≤ 3*(blocksOut bs y a).length+2*y.length := by
  obtain ⟨le,charge⟩ := craft_bounds bs y a (false::z)
  rw [List.length_cons] at le
  rw [protect_length,List.length_reverse,craftTime]
  constructor <;> omega

#print axioms craft_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
