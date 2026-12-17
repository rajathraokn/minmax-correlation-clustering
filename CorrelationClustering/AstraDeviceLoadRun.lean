import CorrelationClustering.AstraDeviceLoad

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def loadCost (t w m : ℕ) := 5*(t+w+m)+9

/-- All input tapes are in forward order. No frame bits are supplied. -/
theorem loader_run (a t x v : Tape) :
    Stops loader (.start,a,t,x,v) (.done,a,protect t [],x.reverse,v.reverse)
      (loadCost t.length x.length v.length) := by
  let u := protect t.reverse a
  have h := load_save .rows a t x v []
  have i := load_centre u x v []
  have j := load_save .centre u x.reverse [] v []
  have k := pull_centre u x v []
  have l := load_mask u v x.reverse []
  have m := load_save .mask u v.reverse x.reverse [] []
  have p := pull_mask u v x.reverse []
  have q := load_restore a t.reverse x.reverse v.reverse []
  simp only [saved,List.append_nil,List.reverse_reverse,List.length_reverse] at h i j k l m p q
  refine ⟨?_,rfl⟩
  let d := (2*t.length+1) + ((x.length+1) + ((2*x.length+1) + ((2*x.length+1) +
    ((v.length+1) + ((2*v.length+1) + ((2*v.length+1) + (3*t.length+1)))))))
  rw [show loadCost t.length x.length v.length = d+1 by unfold loadCost d; omega]
  change drive loader d (.save .rows,protect [] a,t,x,v) = _
  unfold d
  rw [drive_join _ h]
  change drive loader _ (.centre,u,[],x,v) = _
  rw [drive_join _ i,drive_join _ j,drive_join _ k,drive_join _ l,drive_join _ m,
    drive_join _ p]
  exact q

#print axioms loader_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem load_cap (n w : ℕ) (hw : w ≤ n+1) :
    loadCost (n*(2*w+1)+1+w) w n + 1 +
      (countCost n w + 1 + (n*(4*w+3)+(w+1)+1+(n*(60*(n+2)^2+5)+n+2))) ≤
        63*(n+2)^3 := by
  unfold loadCost countCost
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms load_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def rawClass := seqTable loader countedClass (fun _ => Sum.inl CountPC.start)
def rawStart (c : Fin n) (t : Tape) (S : Finset (Fin n)) : Config LoadPC :=
  (.start,unary n,t,wordBits (some c),packedMask S)

/-- The original pass allowance still suffices when every call must
first protect its own row data and reverse the centre and mask. -/
theorem raw_class (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows []
    let hits := (classScan xs U (wireLabel src id) c).1
    runFor rawClass (63*(n+2)^3) (liftCfg Sum.inl (rawStart c t U)) =
      some (.inr (.inr (.inr (.inr (some (decide hits.Nonempty))))),packedMask hits,protect t [],[],[]) := by
  intro xs src t hits
  have load := loader_run (unary n) t (wordBits (some c)) (packedMask U)
  have gen := counter_stops c t (packedMask U).reverse
  have dup := copy_stops c t (packedMask U).reverse
  obtain ⟨k,b,h⟩ := (runFor_iff _ _ _ _).mp (packed_class get cs j L c U [])
  have one := seq_stops (q := packedClass) (fun _ => Sum.inl (Sum.inr none)) dup h
  have two := seq_stops (q := singleClass) (fun _ => Sum.inl CopyPC.loop) gen one
  have full := seq_stops (q := countedClass) (fun _ => Sum.inl CountPC.start) load two
  rw [runFor_iff]
  refine ⟨_,?_,full⟩
  have len : src.rows.length = n :=
    (sourceLabels xs get cs j L).1.property.trans List.length_finRange
  simp only [t,rowInput,List.length_append,wire_length,len,wireSize,List.length_nil,
    Nat.add_zero,wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  apply le_trans _ (load_cap n (labelWidth n) (Nat.size_le.mpr Nat.lt_two_pow_self))
  unfold copyCost
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left b _) _) _

#print axioms raw_class
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
