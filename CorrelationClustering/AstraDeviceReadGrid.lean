import CorrelationClustering.AstraDeviceSeekBound

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def lateHeavy : HeavyPC → Bool
  | .undo | .membership | .flag _ | .restore | .unframe | .bit | .done => true
  | _ => false

def gridIntake : Table HeavyPC := fun q t => if lateHeavy q then none else heavyTable q t

theorem cut_step (a b : Config HeavyPC) (h : step heavyTable a = some b)
    (early : lateHeavy b.1 = false) :
    lateHeavy a.1 = false ∧ step gridIntake a = some b := by
  obtain ⟨q,x,y,u,v⟩ := a
  change lateHeavy q = false ∧ _
  have g : lateHeavy q = false := by
    by_contra e
    cases q <;> try exact e rfl
    all_goals
      cases x with
      | nil => simp [step,heavyTable] at h <;> subst b <;> contradiction
      | cons c xs => cases c <;> simp [step,heavyTable] at h <;> subst b <;> contradiction
  exact ⟨g,by simpa only [step,gridIntake,g,Bool.false_eq_true,if_false] using h⟩

#print axioms cut_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cut_drive {a b : Config HeavyPC} {i : ℕ} (h : drive heavyTable i a = some b)
    (early : lateHeavy b.1 = false) :
    lateHeavy a.1 = false ∧ drive gridIntake i a = some b := by
  induction i generalizing a with
  | zero => simp [drive] at h; subst a; exact ⟨early,rfl⟩
  | succ i ih =>
    rw [drive] at h ⊢
    cases e : step heavyTable a with
    | none => simp [e] at h
    | some c =>
      simp only [e,Option.some_bind] at h
      obtain ⟨ec,g⟩ := ih h
      obtain ⟨ea,f⟩ := cut_step a c e ec
      exact ⟨ea,by rw [f]; exact g⟩

#print axioms cut_drive
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def recordsBack (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n)) :
    List (Fin n) → Tape → Tape
  | [], a => a
  | i::is, a => recordsBack f U is (heavyRecord (f i) (maskBit U i) a)

def intakeCost (f : Fin n → List (Mark (Fin n))) (xs : List (Fin n)) :=
  (xs.map fun i => 1+heavyCost (f i)).sum

theorem cut_list (f : Fin n → List (Mark (Fin n))) (U : Finset (Fin n))
    (xs : List (Fin n)) (a t z v : Tape) :
    Stops gridIntake (.next,a,framed codeTape (xs.map f) ++ t,heavyWidth n z,xs.map (maskBit U) ++ v)
      (.undo,recordsBack f U xs a,false::t,false::heavyWidth n z,v) (intakeCost f xs+1) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    have h := heavy_one (f i) (maskBit U i) a (framed codeTape (xs.map f) ++ t)
      z (xs.map (maskBit U) ++ v)
    have g := (cut_drive h rfl).2
    simp only [intakeCost,List.map_cons,List.sum_cons,framed,List.cons_append,List.append_assoc]
    rw [Nat.add_assoc]
    exact stops_after g (ih _)

#print axioms cut_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
