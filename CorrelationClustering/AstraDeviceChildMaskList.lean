import CorrelationClustering.AstraDeviceChildMaskBlock

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskJobs : List (Finset (Fin n)) → Tape → Tape
  | [], t => false::t
  | P::ps, t => true::protect (packedMask P) (maskJobs ps t)

def emptyBlocks (ps : List (Finset (Fin n))) : List RowBlock :=
  ps.map fun P => (packedMask P,[])

theorem child_mask_list (ps : List (Finset (Fin n))) (a t z v : Tape) :
    drive childMasks (ps.length*(7*n+7)+1) (.next,a,maskJobs ps t,z,v) =
      some (.tail,a,t,z,pushChunk (blocksFeed (emptyBlocks ps.reverse) []) v) := by
  induction ps generalizing v with
  | nil => rw [List.length_nil,zero_mul]; rfl
  | cons P ps ih =>
    let x := packedMask P
    let y := blocksFeed (emptyBlocks ps.reverse) []
    have g := child_mask_block x a (maskJobs ps t) z v
    rw [show x.length = n by simp [x,packedMask]] at g
    have e : blockFeed (x,[]) y = blockFeed (x,[]) [] ++ y := by
      change true::false::protect x.reverse y = (true::false::protect x.reverse []) ++ y
      simp only [protect,List.append_nil,List.cons_append]
    rw [show emptyBlocks (P::ps).reverse = emptyBlocks ps.reverse ++ [(x,[])] by
      rw [List.reverse_cons,emptyBlocks,List.map_append]; rfl,child_feed_last,e,push_chunk,
      List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc]
    exact (drive_join _ g _).trans (ih _)

#print axioms child_mask_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskJobTime (n m : ℕ) (y : Tape) := m*(7*n+7)+1+(3*y.length+1)

theorem child_mask_run (ps : List (Finset (Fin n))) (x y a t z v : Tape) :
    Stops childMasks (.next,a,maskJobs ps.reverse (protect y t),z,protect x.reverse v)
      (.done,a,t,z,protect (x ++ blocksFeed (emptyBlocks ps) y).reverse v)
      (maskJobTime n ps.length y) := by
  have g := child_mask_list ps.reverse a (protect y t) z (protect x.reverse v)
  rw [List.reverse_reverse,List.length_reverse] at g
  have h := stops_after g (child_mask_tail y _ _ _ _)
  have e : blocksFeed (emptyBlocks ps) y = blocksFeed (emptyBlocks ps) [] ++ y :=
    child_feed_append _ [] _
  rw [e,tagged_protect x.reverse,tagged_protect (x ++ _).reverse v]
  rw [tagged_protect x.reverse] at h
  change Stops _ _ (_,a,t,z,pushChunk (x ++ (_ ++ y)) (false::v)) _
  rw [push_chunk,push_chunk]
  exact h

#print axioms child_mask_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
