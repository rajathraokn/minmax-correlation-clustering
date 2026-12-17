import CorrelationClustering.AstraDeviceTickRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def emitFlag : Table Bool
  | false,_ => some (true,.stay,.push false,.stay,.stay)
  | true,_ => none

def emitKeep := seqTable tickTable emitFlag (fun _ => false)

theorem emit_keep (j : ℕ) (a t z v : Tape) :
    Stops emitKeep (.inl (.start .keep),protect j.bits a,false::t,z,v)
      (.inr true,protect j.bits a,false::protect (stampWord j) t,z,v) (tickCost j+1+1) := by
  rw [tagged_protect (stampWord j)]
  have g : Stops emitFlag (false,protect j.bits a,tagged (stampWord j) ++ false::t,z,v)
      (true,protect j.bits a,false::(tagged (stampWord j) ++ false::t),z,v) 1 := ⟨rfl,rfl⟩
  exact seq_stops (q := emitFlag) (fun _ => false) (tick_run .keep j a (false::t) z v) g

def emitSides := seqTable (seqTable tickTable tickTable (fun _ => .start .plus))
  (turnTable false spreadEnd) (fun _ => .first)

theorem emit_sides (j : ℕ) (a t z v : Tape) :
    Stops emitSides (.inl (.inl (.start .minus)),protect j.bits a,false::t,z,v)
      (.inr .done,protect j.bits a,protect (stampRing j) t,z,v)
      (tickCost j+1+tickCost j+1+4) := by
  let u := tagged (stampWord (j-1 : ℤ)) ++ false::t
  let w := tagged (stampWord (j+1 : ℤ)) ++ u
  have g := tick_run .minus j a (false::t) z v
  have h := tick_run .plus j a u z v
  have r : Stops spreadEnd (.first,w,protect j.bits a,z,v)
      (.done,protect (stampRing j) t,protect j.bits a,z,v) 4 := by
    have e : protect (stampRing j) t = true::false::true::false::w := by
      rw [tagged_protect]
      simp [stampRing,w,u,tagged,List.flatMap_append,List.append_assoc]
    rw [e]
    exact ⟨rfl,rfl⟩
  exact seq_stops (q := turnTable false spreadEnd) (fun _ => .first)
    (seq_stops (q := tickTable) (fun _ => .start .plus) g h) (count_redirect false r)

def emitFull := seqTable (seqTable emitKeep emitSides (fun _ => .inl (.inl (.start .minus))))
  (turnTable false (spreadLoop false)) (fun _ => .clear)

def emitTicks (j : ℕ) :=
  tickCost j+1+1+1+(tickCost j+1+tickCost j+1+4)+1+(2*j.size+1)

theorem emit_full (j : ℕ) (a t z v : Tape) :
    Stops emitFull (.inl (.inl (.inl (.start .keep))),protect j.bits a,false::t,z,v)
      (.inr .done,a,protect (stampRing j) (protect (stampWord j) t),z,v) (emitTicks j) := by
  let y := protect (stampRing j) (protect (stampWord j) t)
  have e : Stops (spreadLoop false) (.clear,y,protect j.bits a,z,v)
      (.done,y,a,z,v) (2*j.size+1) := by
    rw [← Nat.size_eq_bits_len]
    exact ⟨spread_clear ..,rfl⟩
  exact seq_stops (q := turnTable false (spreadLoop false)) (fun _ => .clear)
    (seq_stops (q := emitSides) (fun _ => .inl (.inl (.start .minus)))
      (emit_keep j a t z v) (emit_sides j a _ z v)) (count_redirect false e)

#print axioms emit_keep
#print axioms emit_sides
#print axioms emit_full
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
