import CorrelationClustering.AstraDeviceFrame

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

inductive Guard (Q : Type) where
  | start (q : Q)
  | choose (q : Q) (m : Four Bool)
  | replace (q : Q) (m : Four Bool) (a : Four Edit)
  | data (q : Q) (a : Four Edit)
  | flag (q : Q) (a : Four Edit)
  | done (q : Q)
  deriving Fintype

def guardTable (p : Table Q) : Table (Guard Q)
  | .start q, h => some (.choose q (map4 present h),.pop,.pop,.pop,.pop)
  | .choose q m, h =>
    match p q (zip4 peek m h) with
    | none => some (.done q,map4 Edit.push m)
    | some (r,a) => some (.replace r m a,zip4 removeBit m a)
  | .replace r m a, _ => some (.data r a,zip4 returnMark m a)
  | .data r a, _ => some (.flag r a,map4 newBit a)
  | .flag r a, _ => some (.start r,map4 newMark a)
  | .done _, _ => none

def boxed (t : Four Tape) (c : Config Q) : Config (Guard Q) :=
  (.start c.1,zip4 protect c.2 t)
def finished (t : Four Tape) (c : Config Q) : Config (Guard Q) :=
  (.done c.1,zip4 protect c.2 t)

theorem table_step (p : Table Q) (q : Q) (x : Four Tape) :
    step p (q,x) = (p q (top4 x)).map fun z => (z.1,zip4 edit z.2 x) := by
  obtain ⟨i,j,k,l⟩ := x
  simp only [step,top4,map4]
  cases p q (i.head?,j.head?,k.head?,l.head?) <;> rfl

#print axioms table_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem boxed_move {p : Table Q} (t : Four Tape) {a b : Config Q}
    (h : step p a = some b) :
    drive (guardTable p) 5 (boxed t a) = some (boxed t b) := by
  obtain ⟨q,x⟩ := a
  rw [table_step] at h
  cases e : p q (top4 x) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨r,y⟩ := z
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst b
    let u := zip4 protect x t
    change drive (guardTable p) 4 (.choose q (marks u),rest4 u) = _
    rw [drive,table_step]
    simp only [guardTable,u,frame_top,e,Option.map_some,Option.some_bind]
    exact congrArg (fun w => some (Guard.start r,w)) (frame_ops x t y)

#print axioms boxed_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem boxed_halt {p : Table Q} (t : Four Tape) {a : Config Q}
    (h : step p a = none) :
    Stops (guardTable p) (boxed t a) (finished t a) 2 := by
  obtain ⟨q,x⟩ := a
  rw [table_step,Option.map_eq_none_iff] at h
  have restore (v s : Tape) :
      edit (.push (present (protect v s).head?)) (protect v s).tail = protect v s := by
    cases v <;> rfl
  refine ⟨?_,rfl⟩
  let u := zip4 protect x t
  change drive (guardTable p) 1 (.choose q (marks u),rest4 u) = _
  rw [drive,table_step]
  simp only [guardTable,u,frame_top,h,Option.map_some,Option.some_bind,drive,finished]
  simp only [marks,rest4,top4,map4,zip4,restore]

#print axioms boxed_halt
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
