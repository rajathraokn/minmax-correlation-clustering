import CorrelationClustering.AstraDeviceSubtractRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def ratioRecord (x : ℚ) (a : Tape) :=
  true::decide (x.num ≤ 0)::columnTape (ratioColumns x) a

theorem ratio_run (x : ℚ) (d : ℕ) (a t z v : Tape) :
    let s := unary d ++ (false::t)
    drive subTable (subtractCost d (digits x)) (.next,ratioRecord x a,s,z,v) =
      some (.next,a,s,z,ratioAnswer x d::v) := by
  have h := subtract_run d (ratioColumns x) (decide (x.num ≤ 0)) a t z v
  obtain ⟨l,e,g⟩ := ratio_digits x
  simp only [l,withinColumns,e,g] at h
  exact h

#print axioms ratio_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def ratioRecords : List ℚ → Tape → Tape
  | [], a => a
  | x::xs, a => ratioRecords xs (ratioRecord x a)

def ratioWork (d : ℕ) (xs : List ℚ) := (xs.map fun x => subtractCost d (digits x)).sum

theorem ratio_list (xs : List ℚ) (d : ℕ) (a t z v : Tape) :
    let s := unary d ++ (false::t)
    drive subTable (ratioWork d xs) (.next,ratioRecords xs a,s,z,v) =
      some (.next,a,s,z,(xs.map fun x => ratioAnswer x d) ++ v) := by
  intro s
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [show ratioWork d (x::xs) = ratioWork d xs + subtractCost d (digits x) by
      simp [ratioWork,Nat.add_comm],ratioRecords,drive_join _ (ih _)]
    exact ratio_run x d a t z _

#print axioms ratio_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def ratioCost (d : ℕ) (xs : List ℚ) := ratioWork d xs+(d+2)

theorem ratio_batch (xs : List ℚ) (d : ℕ) (a t z v : Tape) :
    Stops subTable (.next,ratioRecords xs (false::a),unary d ++ (false::t),z,v)
      (.done,a,t,z,(xs.map fun x => ratioAnswer x d) ++ v) (ratioCost d xs) := by
  have clear (k : ℕ) (w : Tape) : Stops subTable (.erase,a,unary k ++ (false::t),z,w)
      (.done,a,t,z,w) (k+1) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => exact ⟨ih.1,rfl⟩
  refine stops_after (ratio_list xs d (false::a) t z v) ?_
  exact ⟨(clear d _).1,rfl⟩

#print axioms ratio_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ)

def triangleValues : List (Fin n) → List ℚ
  | [] => []
  | x::xs => triangleValues xs ++ xs.map (fun y => (get x y).1)

theorem triangle_values (cs : List (Fin n)) (u : ℕ) :
    ((triangleValues get cs).map fun x => ratioAnswer x (128*u)) = triangleTape get u cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rw [triangleValues,List.map_append,ih,triangleTape,List.map_map]
    simp only [Function.comp_def,ratio_probe]
    rfl

#print axioms triangle_values
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def triangleInput (get : Fin n → Fin n → ℚ × ℕ) (a : Tape) :=
  ratioRecords (triangleValues get (List.finRange n)) (false::a)

def thresholdCost (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) :=
  ratioCost (128*u) (triangleValues get (List.finRange n))

/-- The scale is shared by every signed rational in the strict upper
triangle. Preserve the source records directly below the comparison data. -/
theorem triangle_run (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (a z v : Tape) :
    Stops subTable (.next,triangleInput get a,unary (128*u) ++ [false],z,v)
      (.done,a,[],z,triangleTape get u (List.finRange n) ++ v) (thresholdCost get u) := by
  have h := ratio_batch (triangleValues get (List.finRange n)) (128*u) a [] z v
  rw [triangle_values] at h
  exact h

#print axioms triangle_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
