import CorrelationClustering.AstraDevice

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- A false marker separates a logical stack from its caller's data.
A true marker introduces one logical bit. -/
def protect (x tail : Tape) := framed (fun b => [b]) x ++ tail

def present (x : Option Bool) := x.getD false

def peek (b : Bool) (x : Option Bool) := if b then x else none

theorem peek_protect (x tail : Tape) :
    peek (present (protect x tail).head?) (protect x tail).tail.head? = x.head? := by
  cases x <;> rfl

#print axioms peek_protect
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- The marker has already been popped. Remove the payload on a
successful pop, restore the marker if needed, then encode a push. -/
def removeBit (b : Bool) : Edit → Edit
  | .pop => if b then .pop else .stay
  | _ => .stay

def returnMark (b : Bool) : Edit → Edit
  | .pop => if b then .stay else .push false
  | _ => .push b

def newBit : Edit → Edit
  | .push x => .push x
  | _ => .stay

def newMark : Edit → Edit
  | .push _ => .push true
  | _ => .stay

theorem edit_protect (x tail : Tape) (a : Edit) :
    let b := present (protect x tail).head?
    edit (newMark a) (edit (newBit a) (edit (returnMark b a)
      (edit (removeBit b a) (protect x tail).tail))) = protect (edit a x) tail := by
  cases a <;> cases x <;> rfl

#print axioms edit_protect
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def map4 {α β : Type} (f : α → β) (x : Four α) : Four β :=
  (f x.1,f x.2.1,f x.2.2.1,f x.2.2.2)

def zip4 {α β γ : Type} (f : α → β → γ) (x : Four α) (y : Four β) : Four γ :=
  (f x.1 y.1,f x.2.1 y.2.1,f x.2.2.1 y.2.2.1,f x.2.2.2 y.2.2.2)

def top4 (x : Four Tape) := map4 List.head? x
def marks (x : Four Tape) := map4 present (top4 x)
def rest4 (x : Four Tape) := map4 List.tail x

theorem frame_top (x t : Four Tape) :
    let input := zip4 protect x t
    zip4 peek (marks input) (top4 (rest4 input)) = top4 x := by
  simp only [marks,rest4,top4,map4,zip4,peek_protect]

#print axioms frame_top
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem frame_ops (x t : Four Tape) (a : Four Edit) :
    let input := zip4 protect x t
    let m := marks input
    let u := zip4 edit (zip4 removeBit m a) (rest4 input)
    let v := zip4 edit (zip4 returnMark m a) u
    let w := zip4 edit (map4 newBit a) v
    zip4 edit (map4 newMark a) w = zip4 protect (zip4 edit a x) t := by
  simp only [marks,rest4,top4,map4,zip4,edit_protect]

#print axioms frame_ops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
