import CorrelationClustering.AstraDeviceChildMask

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_mask_block (x a t z v : Tape) :
    drive childMasks (7*x.length+7) (.next,a,true::protect x t,z,v) =
      some (.next,a,t,z,pushChunk (blockFeed (x,[]) []) v) := by
  let w := true::false::true::true::v
  have g := child_mask_reverse x (false::a) t z w
  rw [pushChunk,← tagged_protect] at g
  have h := child_mask_emit x.reverse a t z w
  rw [List.length_reverse] at h
  have entry : drive childMasks 4 (.next,a,true::protect x t,z,v) =
      some (.mask,false::a,protect x t,z,w) := rfl
  change _ = some (_,a,t,z,pushChunk (true::false::protect x.reverse []) v)
  rw [park_cons,park_cons,show 7*x.length+7 = 4+(3*x.length+1+(4*x.length+2)) by omega,
    drive_join _ entry,drive_join _ g]
  exact h

#print axioms child_mask_block
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_feed_append (bs : List RowBlock) (a t : Tape) :
    blocksFeed bs (a ++ t) = blocksFeed bs a ++ t := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have eq : blockFeed b (a ++ t) = blockFeed b a ++ t := by
      rw [blockFeed,blockFeed,child_raw_append,child_raw_append b.2 (false::protect b.1.reverse a)]
      simp only [protect,List.append_assoc,List.cons_append]
    rw [blocksFeed,eq,ih,blocksFeed]

#print axioms child_feed_append
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_feed_last (bs : List RowBlock) (b : RowBlock) (t : Tape) :
    blocksFeed (bs ++ [b]) t = blockFeed b (blocksFeed bs t) := by
  induction bs generalizing t with
  | nil => rfl
  | cons c bs ih => rw [List.cons_append,blocksFeed,ih,blocksFeed]

#print axioms child_feed_last
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
