import CorrelationClustering.AstraDeviceTouchLookup

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive TouchPC where
  | next | member | enter | choose (hit : Bool)
  | beginKey (b : Bool) | flag (b : Bool) | tag (b : Bool)
  | pair (b : Bool) | bit (b : Bool) | done
  deriving Fintype

abbrev TouchState := Sum (Guard Phase) TouchPC

def touchAnswer : Guard Phase → Bool
  | .done (.halt b) => b
  | _ => false

/-- Look up a split label in the table of hit labels. Use the
split key only for untouched vertices in U. Consume both words. -/
def touchDriver : Table TouchState
  | .inl q, h =>
    match guardTable lookup q h with
    | some (r,e) => some (.inl r,e)
    | none => some (.inr (.choose (touchAnswer q)),.stay,.stay,.pop,.pop)
  | .inr .next, (some true,_,_,_) => some (.inr .member,.pop,.stay,.stay,.stay)
  | .inr .member, (some u,_,_,_) => some (.inr .enter,.pop,.stay,.push u,.push false)
  | .inr .enter, _ => some (.inl (.start .seek),.stay,.stay,.push false,.stay)
  | .inr (.choose h), (_,_,some u,_) => some (.inr (.beginKey (u && !h)),.stay,.stay,.pop,.stay)
  | .inr (.beginKey b), _ => some (.inr (.flag b),.stay,.stay,.push true,.stay)
  | .inr (.flag b), _ => some (.inr (.tag b),.stay,.stay,.push true,.stay)
  | .inr (.tag b), _ => some (.inr (.pair b),.stay,.stay,.push b,.stay)
  | .inr (.pair b), (some true,_,_,some true) => some (.inr (.bit b),.pop,.stay,.push true,.pop)
  | .inr (.bit b), (some x,_,_,some y) =>
    some (.inr (.pair b),.pop,.stay,.push (if b then x else y),.pop)
  | .inr (.pair _), (some false,_,_,some false) => some (.inr .next,.pop,.stay,.push false,.pop)
  | .inr .next, (some false,_,_,_) => some (.inr .done,.pop,.stay,.push false,.stay)
  | _, _ => none

theorem touch_lift (a b : Config (Guard Phase)) (h : step (guardTable lookup) a = some b) :
    step touchDriver (liftCfg Sum.inl a) = some (liftCfg Sum.inl b) := by
  obtain ⟨q,x⟩ := a
  rw [table_step] at h
  change step touchDriver (.inl q,x) = _
  rw [table_step]
  cases e : guardTable lookup q (top4 x) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨r,y⟩ := z
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst b
    simp only [touchDriver,e,Option.map_some,liftCfg]

#print axioms touch_lift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_pair (b : Bool) (x y a t z v : Tape) (len : y.length = x.length) :
    drive touchDriver (2*x.length+1) (.inr (.pair b),protect x a,t,z,protect y v) =
      some (.inr .next,a,t,logged (if b then x else y) z,v) := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => cases b <;> rfl
    | cons => simp at len
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
        show (if b then c::x else d::y) = (if b then c else d)::(if b then x else y) by
          cases b <;> rfl,seek_move]
      exact ih y ((if b then c else d)::true::z) (by simpa using len)

#print axioms touch_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
