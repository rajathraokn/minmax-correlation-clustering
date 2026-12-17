import CorrelationClustering.AstraDeviceClassRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Drop the end marker and consume both reversed masks together.
Emit the intersection in forward order and keep a nonemptiness flag. -/
def intersectTable : Table (Option Bool)
  | none, _ => some (some false,.pop,.stay,.stay,.stay)
  | some b, (_,_,some x,some y) => some (some (b || (x && y)),.push (x && y),.stay,.pop,.pop)
  | _, _ => none

theorem intersect_run {α : Type} (f g : α → Bool) (xs : List α) (o t : Tape) (b : Bool) :
    let test := fun x => f x && g x
    Stops intersectTable (some b,o,t,xs.map f,xs.map g)
      (some (b || xs.any test),(xs.map test).reverse ++ o,t,[],[]) xs.length := by
  intro test
  induction xs generalizing o b with
  | nil => simp [Stops,drive,step,intersectTable]
  | cons x xs ih =>
    have h := ih (test x :: o) (b || test x)
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.any_cons,← Bool.or_assoc,List.length_cons]
    exact ⟨h.1,h.2⟩

#print axioms intersect_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {n : ℕ}

theorem intersect_mask (P U : Finset (Fin n)) (t : Tape) :
    Stops intersectTable (none,[false],t,(packedMask P).reverse,(packedMask U).reverse)
      (some (decide (P ∩ U).Nonempty),packedMask (P ∩ U),t,[],[]) (n+1) := by
  have h := intersect_run (maskBit P) (maskBit U) (List.finRange n).reverse [] t false
  have eq : (fun x => maskBit P x && maskBit U x) = maskBit (P ∩ U) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp [maskBit_iff]
  have any : (List.finRange n).reverse.any (maskBit (P ∩ U)) = decide (P ∩ U).Nonempty := by
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true,maskBit_iff,Finset.Nonempty]
  dsimp only at h
  rw [eq,any] at h
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,Bool.false_or,
    List.length_reverse,List.length_finRange] at h
  exact ⟨h.1,h.2⟩

#print axioms intersect_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
