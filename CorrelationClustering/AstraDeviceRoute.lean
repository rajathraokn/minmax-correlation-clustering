import CorrelationClustering.AstraDevicePairInput

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Directed transfers between the four stacks. The other two stacks
stay fixed throughout a transfer. -/
inductive Route where
  | ab | ac | ba | bc | bd | ca | cb | db
  deriving Fintype

def layout {α : Type} : Route → α → α → α → α → Four α
  | .ab, i,j,k,l => (i,j,k,l)
  | .ac, i,j,k,l => (i,k,j,l)
  | .ba, i,j,k,l => (j,i,k,l)
  | .bc, i,j,k,l => (k,i,j,l)
  | .bd, i,j,k,l => (k,i,l,j)
  | .ca, i,j,k,l => (j,k,i,l)
  | .cb, i,j,k,l => (k,j,i,l)
  | .db, i,j,k,l => (k,j,l,i)

def tip {α : Type} : Route → Four α → α
  | .ab, z | .ac, z => z.1
  | .ba, z | .bc, z | .bd, z => z.2.1
  | .ca, z | .cb, z => z.2.2.1
  | .db, z => z.2.2.2

theorem route_tip (r : Route) (x y a b : Tape) :
    tip r (top4 (layout r x y a b)) = x.head? := by
  cases r <;> rfl

#print axioms route_tip
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive Leg where
  | parkKey | moveKey | parkThird | wrapThird | parkFourth | wrapFourth | seal
  | parkLabel | parkMask | saveLabel | saveMask | done
  deriving Fintype

def route : Leg → Route
  | .parkKey | .parkThird => .cb
  | .moveKey | .saveLabel => .ba
  | .wrapThird => .bc
  | .parkFourth => .db
  | .wrapFourth => .bd
  | .parkLabel => .ab
  | .parkMask => .ac
  | .saveMask => .ca
  | _ => .ab

def nextLeg : Leg → Leg
  | .parkKey => .moveKey
  | .moveKey => .parkThird
  | .parkThird => .wrapThird
  | .wrapThird => .parkFourth
  | .parkFourth => .wrapFourth
  | .wrapFourth => .seal
  | .parkLabel => .parkMask
  | .parkMask => .saveLabel
  | .saveLabel => .saveMask
  | _ => .done

inductive Shift where
  | begin | raw | test | payload | mark | stamp
  deriving Fintype

abbrev RoutePC := Leg × Shift

def mode : Leg → Shift
  | .parkThird | .parkFourth | .parkMask => .raw
  | _ => .test

def hop (l : Leg) (q : Shift) (i j : Edit) : Option (RoutePC × Four Edit) :=
  some ((l,q),layout (route l) i j .stay .stay)

def router : Table RoutePC
  | (.done,.begin), _ => none
  | (.seal,.begin), _ => some ((.done,.begin),.stay,.stay,.push false,.push false)
  | (l,.begin), _ => hop l (mode l) .stay (.push false)
  | (l,.raw), t =>
    match tip (route l) t with
    | some b => hop l .mark .pop (.push b)
    | none => some ((nextLeg l,.begin),.stay,.stay,.stay,.stay)
  | (l,.mark), _ => hop l .raw .stay (.push true)
  | (l,.test), t =>
    match tip (route l) t with
    | some true => hop l .payload .pop .stay
    | _ => some ((nextLeg l,.begin),layout (route l) .pop .stay .stay .stay)
  | (l,.payload), t => hop l .stamp .pop (.push (present (tip (route l) t)))
  | (l,.stamp), _ => hop l .test .stay (.push true)

def atLeg (l : Leg) (q : Shift) (x y a b : Tape) : Config RoutePC :=
  ((l,q),layout (route l) x y a b)

theorem route_step (l : Leg) (q r : Shift) (x y a b : Tape) (i j : Edit)
    (h : router (l,q) (top4 (layout (route l) x y a b)) = hop l r i j) :
    step router (atLeg l q x y a b) = some (atLeg l r (edit i x) (edit j y) a b) := by
  unfold atLeg
  rw [table_step,h]
  unfold hop
  cases route l <;> rfl

#print axioms route_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
