import CorrelationClustering.AstraDeviceEmitFull

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def emitStart : Table (Bool × Bool)
  | (false,false),(_,_,some b,_) => some ((b,true),.stay,.push false,.stay,.stay)
  | (false,true),_ => some ((true,false),.stay,.push false,.stay,.stay)
  | _,_ => none

def emitTable := seqTable emitStart emitFull (fun p =>
  if p.2 then .inl (.inl (.inl (.start .keep))) else .inr .done)

def emitWord (c j : ℕ) (a : Tape) := if c = 0 then a else protect j.bits a

def emitTime (c j : ℕ) := if c = 0 then 3 else 1+1+emitTicks j

theorem emit_start (c j : ℕ) (a t z v : Tape) :
    Stops emitTable (.inl (false,false),emitWord c j a,t,unary c ++ false::z,v)
      (.inr (.inr .done),a,stampHead c j t,unary c ++ false::z,v) (emitTime c j) := by
  cases c with
  | zero => exact ⟨rfl,rfl⟩
  | succ c =>
    let u := unary (c+1) ++ false::z
    have e : Stops emitStart ((false,false),protect j.bits a,t,u,v)
        ((true,true),protect j.bits a,false::t,u,v) 1 := ⟨rfl,rfl⟩
    exact seq_stops (q := emitFull) (fun p =>
      if p.2 then .inl (.inl (.inl (.start .keep))) else .inr .done)
      e (emit_full j a t u v)

theorem emit_rate (hn : 0 < n) (c j : ℕ) :
    emitTime c j+1 ≤ 48*(stampTape n c j []).length := by
  have hw : (stampWord j).length = 2*j.size+2 := by
    simp only [stampWord,replyThreshold,List.length_cons,protect_length,List.length_reverse,
      Nat.size_eq_bits_len,Int.natAbs_natCast,List.length_nil]
  have h := Nat.le_mul_of_pos_left (spreadRow c (stampWord j)).length hn
  simp only [stampTape,spreadBlock,spreadRow,List.length_append,List.length_cons,
    List.length_nil,spread_length,hw] at h ⊢
  unfold emitTime emitTicks tickCost
  split
  · omega
  · rename_i hc
    have := Nat.le_mul_of_pos_left (2*j.size+2) (Nat.pos_of_ne_zero hc)
    omega

theorem emit_cap (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k : ℕ) :
    emitTime S.card (chosenTick get S m u k)+1 ≤ 48*limitWork (gridQueries get S m u k) := by
  have h := stamp_length (gridQueries get S m u k)
  rw [stamp_grid] at h
  exact (emit_rate hn _ _).trans (Nat.mul_le_mul_left 48 h)

#print axioms emit_start
#print axioms emit_rate
#print axioms emit_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
