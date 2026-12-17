import CorrelationClustering.AstraDeviceTickScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem tick_restore (x a t z v : Tape) :
    drive tickTable (3*x.length+1) (.back,a,t,protect x z,v) =
      some (.done,pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] x a]
    exact ih _

theorem tick_frame (m : TickMode) (j : ℕ) (t : Tape) :
    tickOut (tickDigits m j.bits) (true::false::t) =
      tagged (stampWord (tickValue j m)) ++ t := by
  rw [tick_value]
  simp [tickOut,stampWord,replyThreshold,radiusSign,tagged_protect,tagged,
    List.flatMap_append,List.append_assoc]

def tickCost (j : ℕ) := 9*j.size+10

theorem tick_run (m : TickMode) (j : ℕ) (a t z v : Tape) :
    Stops tickTable (.start m,protect j.bits a,t,z,v)
      (.done,protect j.bits a,tagged (stampWord (tickValue j m)) ++ t,z,v) (tickCost j) := by
  have g : drive tickTable (6*j.bits.length+7+2) (.start m,protect j.bits a,t,z,v) =
      some (.back,false::a,tagged (stampWord (tickValue j m)) ++ t,protect j.bits.reverse z,v) := by
    rw [← tick_frame,tagged_protect j.bits.reverse]
    exact tick_scan m j.bits a (true::false::t) (false::z) v
  have h := tick_restore j.bits.reverse (false::a) (tagged (stampWord (tickValue j m)) ++ t) z v
  simp only [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at h
  refine ⟨?_,rfl⟩
  rw [show tickCost j = 6*j.bits.length+7+2+(3*j.bits.length+1) by
    rw [tickCost,Nat.size_eq_bits_len]; omega,drive_join _ g]
  exact h

#print axioms tick_restore
#print axioms tick_frame
#print axioms tick_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
