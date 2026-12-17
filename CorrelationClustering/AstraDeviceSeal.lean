import CorrelationClustering.AstraDeviceActiveCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sealBits : Mark (Fin n) → Tape
  | none => [false]
  | some x => true :: markBits x

theorem seal_prefix : Prefix (@sealBits n) (fun _ => True) := by
  intro x y _ _ u v h
  cases x <;> cases y <;> simp only [sealBits,List.cons_append,List.cons.injEq,
    List.nil_append,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at h
  · exact ⟨rfl,h⟩
  · rename_i x y
    simp only [markBits,List.append_assoc,wordBits] at h
    obtain ⟨a,g⟩ := field_prefix _ _ _ (code_lt x.1) (code_lt y.1) _ _ h
    obtain ⟨b,t⟩ := field_prefix _ _ _ (code_lt (some x.2)) (code_lt (some y.2)) u v g
    refine ⟨congrArg some (Prod.ext ?_ ?_),t⟩
    · simpa only [decode_code] using congrArg (labelDecode n) a
    · simpa only [decode_code,Option.some.injEq] using congrArg (labelDecode n) b

#print axioms seal_prefix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive SealPC where
  | clear (flag : Bool) | discard | done
  deriving Fintype

def sealTable : Table SealPC
  | .clear b, (_,some _,_,_) => some (.clear b,.stay,.pop,.stay,.stay)
  | .clear true, _ => some (.done,.push true,.stay,.stay,.stay)
  | .clear false, _ => some (.discard,.stay,.stay,.stay,.stay)
  | .discard, (some _,_,_,_) => some (.discard,.pop,.stay,.stay,.stay)
  | .discard, _ => some (.done,.push false,.stay,.stay,.stay)
  | _, _ => none

theorem seal_clear (b : Bool) (x y : Tape) :
    drive sealTable y.length (.clear b,x,y,[],[]) = some (.clear b,x,[],[],[]) := by
  induction y with
  | nil => rfl
  | cons d y ih => cases b <;> exact ih

#print axioms seal_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seal_run (b : Bool) (v : MarkKey n) (t : Tape) :
    ∃ k ≤ t.length + 2*labelWidth n + 2,
      Stops sealTable (.clear b,markBits v,t,[],[])
        (.done,sealBits (if b then some v else none),[],[],[]) k := by
  have clear := seal_clear b (markBits v) t
  cases b
  · have drop (x : Tape) : Stops sealTable (.discard,x,[],[],[]) (.done,[false],[],[],[]) (x.length+1) := by
      induction x with
      | nil => exact ⟨rfl,rfl⟩
      | cons c x ih => exact ⟨ih.1,rfl⟩
    have d := drop (markBits v)
    refine ⟨t.length + ((markBits v).length+2),?_,stops_after clear ⟨d.1,rfl⟩⟩
    simp only [markBits,List.length_append,wordBits,field_length]
    omega
  · exact ⟨t.length+1,by omega,stops_after clear ⟨rfl,rfl⟩⟩

#print axioms seal_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seal_bound (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) :
    1+((markTape S f).length+2*labelWidth n+2) ≤ 126*(n+2)^3 := by
  have l : ((markRows S f).map markBits).length ≤ n := by
    simp only [markRows,List.length_map]
    exact (List.length_filter_le _ _).trans List.length_finRange.le
  have t := framed_length id ((markRows S f).map markBits) (2*labelWidth n) (by
    intro w hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    simp [markBits,wordBits,field_length,two_mul])
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have a : (markTape S f).length ≤ n*(1+2*(n+1))+1 := t.trans (by gcongr)
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms seal_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
