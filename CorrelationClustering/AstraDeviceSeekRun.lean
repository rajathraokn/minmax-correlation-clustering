import CorrelationClustering.AstraDeviceSeekEntry

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The matching key can occur several times. Each query is drawn from
the table, so it always has a representative. -/
theorem seek_first (i : Fin n) (x a t z v : Tape) (rows : BitRows n)
    (has : (i,x) ∈ rows) :
    ∃ k ≤ 6*(scanBits i x rows).2 + v.length + 1,
      drive seekKeys k (.cmp true,protect x a,keyIndex rows t,false::z,v) =
        some (.next,a,v.reverse ++ keyIndex rows t,protect (wordBits (some (scanBits i x rows).1)) z,[]) := by
  induction rows generalizing v with
  | nil => simp at has
  | cons p ys ih =>
    obtain ⟨j,y⟩ := p
    have r := seek_row j x y a (keyIndex ys t) z v
    have c := seek_charge j x y v
    rw [keyIndex,scanBits]
    dsimp only
    by_cases h : y = x
    · rw [if_pos h] at r ⊢
      refine ⟨visitTime n x y + ((keyLog j y v).length+1),by dsimp only; omega,?_⟩
      rw [drive_join _ r,seek_restore,seek_log]
    · rw [if_neg h] at r ⊢
      have hy : (i,x) ∈ ys := (List.mem_cons.mp has).resolve_left (fun e => h (congrArg Prod.snd e.symm))
      obtain ⟨k,b,g⟩ := ih (keyLog j y v) hy
      rw [seek_log] at g
      refine ⟨visitTime n x y+k,by dsimp only; omega,?_⟩
      rw [drive_join _ r]
      exact g

#print axioms seek_first
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_query (p : Fin n × Tape) (rows : BitRows n) (a t z : Tape) (has : p ∈ rows) :
    ∃ k ≤ 6*(scanBits p.1 p.2 rows).2+2,
      drive seekKeys k (.next,true::protect p.2 a,keyIndex rows t,z,[]) =
        some (.next,a,keyIndex rows t,protect (wordBits (some (scanBits p.1 p.2 rows).1)) z,[]) := by
  obtain ⟨i,x⟩ := p
  obtain ⟨k,b,g⟩ := seek_first i x a t z [] rows has
  exact ⟨k+1,Nat.succ_le_succ b,g⟩

#print axioms seek_query
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
