import CorrelationClustering.AstraDevicePassWriterCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

-- Census controller and scan invariants contributed by Claude Code Fable 5.2.
inductive CensusPC
  | ini | scn | x0 | x1 | x2 | y0 | y1 | y2 | w0 | w1 | w2 | u0 | u1 | u2
  | bak | p0 | p1 | p2 | q0 | q1 | q2 | cnt | fin
  deriving DecidableEq, Fintype

def census : Table CensusPC := fun q h =>
  match q, h with
  | .ini, _ => some (.scn, .stay, .stay, .push false, .push false)
  | .scn, (_, some true, _, _) => some (.x0, .stay, .pop, .push true, .push false)
  | .scn, (_, some false, _, _) => some (.w0, .stay, .pop, .stay, .push false)
  | .x0, (_, some true, _, _) => some (.x1, .stay, .pop, .stay, .stay)
  | .x0, (_, some false, _, _) => some (.y0, .stay, .pop, .stay, .push false)
  | .x1, (_, some b, _, _) => some (.x2, .stay, .pop, .stay, .push b)
  | .x2, _ => some (.x0, .stay, .stay, .stay, .push true)
  | .y0, (_, some true, _, _) => some (.y1, .stay, .pop, .stay, .stay)
  | .y0, (_, some false, _, _) => some (.scn, .stay, .pop, .stay, .push true)
  | .y1, (_, some b, _, _) => some (.y2, .stay, .pop, .stay, .push b)
  | .y2, _ => some (.y0, .stay, .stay, .stay, .push true)
  | .w0, (_, some true, _, _) => some (.w1, .stay, .pop, .stay, .stay)
  | .w0, (_, some false, _, _) => some (.u0, .stay, .stay, .stay, .stay)
  | .w1, (_, some b, _, _) => some (.w2, .stay, .pop, .stay, .push b)
  | .w2, _ => some (.w0, .stay, .stay, .stay, .push true)
  | .u0, (_, _, _, some true) => some (.u1, .push true, .stay, .stay, .pop)
  | .u0, (_, _, _, some false) => some (.bak, .stay, .push false, .stay, .pop)
  | .u1, (_, _, _, some b) => some (.u2, .stay, .push b, .stay, .pop)
  | .u2, _ => some (.u0, .stay, .push true, .stay, .stay)
  | .bak, (_, _, _, some true) => some (.p0, .stay, .push false, .stay, .pop)
  | .bak, (_, _, _, some false) => some (.cnt, .stay, .push false, .stay, .pop)
  | .p0, (_, _, _, some true) => some (.p1, .stay, .stay, .stay, .pop)
  | .p0, (_, _, _, some false) => some (.q0, .stay, .push false, .stay, .pop)
  | .p1, (_, _, _, some b) => some (.p2, .stay, .push b, .stay, .pop)
  | .p2, _ => some (.p0, .stay, .push true, .stay, .stay)
  | .q0, (_, _, _, some true) => some (.q1, .stay, .stay, .stay, .pop)
  | .q0, (_, _, _, some false) => some (.bak, .stay, .push true, .stay, .pop)
  | .q1, (_, _, _, some b) => some (.q2, .stay, .push b, .stay, .pop)
  | .q2, _ => some (.q0, .stay, .push true, .stay, .stay)
  | .cnt, (_, _, some true, _) => some (.cnt, .stay, .push true, .pop, .stay)
  | .cnt, (_, _, some false, _) => some (.fin, .stay, .stay, .pop, .stay)
  | _, _ => none

def censusRows : List (Tape × Tape) → Tape → Tape
  | [], t => false :: t
  | (x, y) :: ds, t => true :: protect x (protect y (censusRows ds t))

def csStash : Tape → Tape → Tape
  | [], d => d
  | b :: x, d => csStash x (true :: b :: d)

def csStashRows : List (Tape × Tape) → Tape → Tape
  | [], d => d
  | (x, y) :: ds, d => csStashRows ds (true :: csStash y (false :: csStash x (false :: d)))

def csTally : Nat → Tape → Tape
  | 0, c => c
  | n + 1, c => csTally n (true :: c)

def csCost : List (Tape × Tape) → Nat
  | [] => 0
  | (x, y) :: ds => 3 * x.length + 3 * y.length + 3 + csCost ds

theorem cs_cat {i j n : Nat} {c d e : Config CensusPC} (h₁ : drive census i c = some d)
    (h₂ : drive census j d = some e) (hn : n = i + j) : drive census n c = some e := by
  subst hn
  exact (drive_join census h₁ j).trans h₂

#print axioms cs_cat
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
