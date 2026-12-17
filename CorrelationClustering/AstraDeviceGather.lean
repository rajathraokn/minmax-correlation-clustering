import CorrelationClustering.AstraDeviceMarkGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive GatherPC where
  | next | pour (more : Bool) | bit (more : Bool) | flag (more : Bool) | done
  | tag | sentinel (keep : Bool) | left (keep : Bool) | take (keep right : Bool)
  | right (keep : Bool) | save (keep right : Bool) | drain (keep : Bool) | put (keep : Bool)
  deriving Fintype

abbrev Gather (Q : Type) := Sum (Guard Q) GatherPC

def keepEdit (keep b : Bool) : Edit := if keep then .push b else .stay

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

/-- Stack two accumulates the active table. Stage a reversed payload from
stack three above it, invoke the protected callee and prepend the two
returned words only when the membership bit following the call is set. -/
def gather : Table (Gather Q)
  | .inl r, h =>
    match guardTable p r h with
    | some (s,a) => some (.inl s,a)
    | none => some (.inr .tag,.stay,.stay,.pop,.pop)
  | .inr .next, (some b,_,_,_) => some (.inr (.pour b),.pop,.push false,.stay,.stay)
  | .inr (.pour b), (_,_,some true,_) => some (.inr (.bit b),.stay,.stay,.pop,.stay)
  | .inr (.bit b), (_,_,some d,_) => some (.inr (.flag b),.stay,.push d,.pop,.stay)
  | .inr (.flag b), _ => some (.inr (.pour b),.stay,.push true,.stay,.stay)
  | .inr (.pour true), _ => some (.inl (.start q),.stay,.stay,.pop,.stay)
  | .inr (.pour false), _ => some (.inr .done,.stay,.stay,.pop,.stay)
  | .inr .tag, (_,_,some k,_) => some (.inr (.sentinel k),.stay,.stay,.pop,.stay)
  | .inr (.sentinel k), _ => some (.inr (.left k),.stay,.stay,.push false,.stay)
  | .inr (.left k), (some true,_,_,_) => some (.inr (.take k false),.pop,.stay,.stay,.stay)
  | .inr (.left k), _ => some (.inr (.right k),.pop,.stay,.stay,.stay)
  | .inr (.take k false), (some b,_,_,_) => some (.inr (.save k false),.pop,.stay,.push b,.stay)
  | .inr (.save k false), _ => some (.inr (.left k),.stay,.stay,.push true,.stay)
  | .inr (.right k), (_,some true,_,_) => some (.inr (.take k true),.stay,.pop,.stay,.stay)
  | .inr (.take k true), (_,some b,_,_) => some (.inr (.save k true),.stay,.pop,.push b,.stay)
  | .inr (.save k true), _ => some (.inr (.right k),.stay,.stay,.push true,.stay)
  | .inr (.right k), _ => some (.inr (.drain k),.stay,.pop,.stay,.stay)
  | .inr (.drain k), (_,_,some true,_) => some (.inr (.put k),.stay,.stay,.pop,.stay)
  | .inr (.put k), (_,_,some b,_) => some (.inr (.drain k),.stay,keepEdit k b,.pop,.stay)
  | .inr (.drain k), _ => some (.inr .next,.stay,keepEdit k true,.pop,.stay)
  | _, _ => none

theorem gather_lift (a b : Config (Guard Q)) (h : step (guardTable p) a = some b) :
    step (gather p q) (liftCfg Sum.inl a) = some (liftCfg Sum.inl b) := by
  obtain ⟨r,x⟩ := a
  rw [table_step] at h
  change step (gather p q) (.inl r,x) = _
  rw [table_step]
  cases e : guardTable p r (top4 x) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨s,y⟩ := z
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst b
    simp only [gather,e,Option.map_some,liftCfg]

#print axioms gather_lift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

theorem gather_pour (b : Bool) (x y v a t u : Tape) :
    drive (gather p q) (3*v.length)
      (.inr (.pour b),x,protect a t,protect v y,u) =
      some (.inr (.pour b),x,protect (v.reverse ++ a) t,protect [] y,u) := by
  induction v generalizing a with
  | nil => rfl
  | cons d v ih =>
    rw [List.length_cons,show 3*(v.length+1) = 3*v.length+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b <;> exact ih (d::a)

#print axioms gather_pour
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

theorem gather_left (k : Bool) (x y z a t u : Tape) :
    drive (gather p q) (3*x.length+1)
      (.inr (.left k),protect x z,y,protect a t,u) =
      some (.inr (.right k),z,y,protect (x.reverse ++ a) t,u) := by
  induction x generalizing a with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::a)

#print axioms gather_left
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

theorem gather_right (k : Bool) (x y z a t u : Tape) :
    drive (gather p q) (3*y.length+1)
      (.inr (.right k),x,protect y z,protect a t,u) =
      some (.inr (.drain k),x,z,protect (y.reverse ++ a) t,u) := by
  induction y generalizing a with
  | nil => rfl
  | cons d y ih =>
    rw [List.length_cons,show 3*(y.length+1)+1 = (3*y.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::a)

#print axioms gather_right
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

theorem gather_drain (k : Bool) (x y v t u : Tape) :
    drive (gather p q) (2*v.length+1)
      (.inr (.drain k),x,y,protect v t,u) =
      some (.inr .next,x,(if k then true :: (v.reverse ++ y) else y),t,u) := by
  induction v generalizing y with
  | nil => cases k <;> rfl
  | cons d v ih =>
    rw [List.length_cons,show 2*(v.length+1)+1 = (2*v.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases k
    · exact ih y
    · exact ih (d::y)

#print axioms gather_drain
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
