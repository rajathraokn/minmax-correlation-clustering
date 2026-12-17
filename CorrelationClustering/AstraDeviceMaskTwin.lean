import CorrelationClustering.AstraDevicePrefixSuffix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

-- Controller and proof contributed by Claude Code Fable 5.2.
inductive MaskTwinPC where
  | start | cp1 | cp2 | cp3
  | rv0 | rv1 | rv2 | rv3
  | ex0 | ex1 | ex2 | ex3 | ex4 | ex5 | ex6
  | fn1 | fn2 | fn3 | fn4
  | rs1 | rs2 | rs3
  | halt
  deriving DecidableEq, Fintype

/-- Raw pairs `true, b` for each bit of the first list, then the second list. -/
def twinTag : List Bool → List Bool → List Bool
  | [], t => t
  | b :: x, t => true :: b :: twinTag x t

/-- Doubly tagged bits `true, true, true, b`, then the second list. -/
def twinQuad : List Bool → List Bool → List Bool
  | [], t => t
  | b :: x, t => true :: true :: true :: b :: twinQuad x t

def maskTwin : Table MaskTwinPC := fun q r =>
  match q with
  -- copy the word on stack two onto stacks one and four
  | .start => some (.cp1, .push false, .stay, .stay, .push false)
  | .cp1 =>
    match r.2.1 with
    | some true => some (.cp2, .stay, .pop, .stay, .stay)
    | some false => some (.rv0, .stay, .pop, .stay, .stay)
    | none => none
  | .cp2 =>
    match r.2.1 with
    | some b => some (.cp3, .push b, .pop, .stay, .push b)
    | none => none
  | .cp3 => some (.cp1, .push true, .stay, .stay, .push true)
  -- reverse stack one onto stack three
  | .rv0 => some (.rv1, .stay, .stay, .push false, .stay)
  | .rv1 =>
    match r.1 with
    | some true => some (.rv2, .pop, .stay, .stay, .stay)
    | some false => some (.ex0, .pop, .stay, .stay, .stay)
    | none => none
  | .rv2 =>
    match r.1 with
    | some b => some (.rv3, .pop, .stay, .push b, .stay)
    | none => none
  | .rv3 => some (.rv1, .stay, .stay, .push true, .stay)
  -- pop stack three, push the doubly tagged prefix onto stack two
  | .ex0 => some (.ex1, .stay, .push false, .stay, .stay)
  | .ex1 => some (.ex2, .stay, .push true, .stay, .stay)
  | .ex2 =>
    match r.2.2.1 with
    | some true => some (.ex3, .stay, .stay, .pop, .stay)
    | some false => some (.fn1, .stay, .push false, .pop, .stay)
    | none => none
  | .ex3 =>
    match r.2.2.1 with
    | some b => some (.ex4, .stay, .push b, .pop, .stay)
    | none => none
  | .ex4 => some (.ex5, .stay, .push true, .stay, .stay)
  | .ex5 => some (.ex6, .stay, .push true, .stay, .stay)
  | .ex6 => some (.ex2, .stay, .push true, .stay, .stay)
  | .fn1 => some (.fn2, .stay, .push true, .stay, .stay)
  | .fn2 => some (.fn3, .stay, .push false, .stay, .stay)
  | .fn3 => some (.fn4, .stay, .push false, .stay, .stay)
  | .fn4 => some (.rs1, .stay, .push false, .stay, .stay)
  -- restore the saved copy from stack four onto stack two
  | .rs1 =>
    match r.2.2.2 with
    | some true => some (.rs2, .stay, .stay, .stay, .pop)
    | some false => some (.halt, .stay, .push false, .stay, .pop)
    | none => none
  | .rs2 =>
    match r.2.2.2 with
    | some b => some (.rs3, .stay, .push b, .stay, .pop)
    | none => none
  | .rs3 => some (.rs1, .stay, .push true, .stay, .stay)
  | .halt => none

theorem mask_twin_protect (X t : Tape) : protect X t = twinTag X (false :: t) := by
  induction X with
  | nil => rfl
  | cons b X ih => exact congrArg (fun l : List Bool => true :: b :: l) ih

#print axioms mask_twin_protect
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_protect_tag (X w s : Tape) :
    protect (twinTag X w) s = twinQuad X (protect w s) := by
  induction X with
  | nil => rfl
  | cons b X ih => exact congrArg (fun l : List Bool => true :: true :: true :: b :: l) ih

#print axioms mask_twin_protect_tag
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_final (U w s : Tape) :
    protect (false :: protect U w) s =
      true :: false :: twinQuad U (true :: false :: protect w s) := by
  rw [mask_twin_protect U w]
  exact congrArg (fun l : List Bool => true :: false :: l) (mask_twin_protect_tag U (false :: w) s)

#print axioms mask_twin_final
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
