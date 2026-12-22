import Polylog.RenameWord

/-! Unary grid size produces the full ordered sequence 0/m through
m/m. The construction agrees with rational division also when m=0. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Fund.Packed
open BinaryRational (natWords natWords_computes natWords_bits divWords_computes divWords_pair)

noncomputable def indices (u : Word) :=
  WordList.Indices.run (WordList.repeatWords (pairBits (u,[])))

noncomputable def indices_machine : PolyComputes indices :=
  let proof := after (after (id_computes.pair (const_computes [])) WordList.repeatWords_computes)
    WordList.Indices.run_computes
  proof

theorem indices_eq (u : Word) :
    indices u = WordList.encode ((List.range u.length).map Nat.bits) := by
  rw [indices,WordList.repeatWords_pair,WordList.Indices.run_encode,List.length_replicate]

def ratio (x : Word) :=
  Numeric.divide (pairBits (natWords (discardPrefix x),natWords (extractPrefix x)))

noncomputable def ratio_machine : PolyComputes ratio :=
  let proof := after ((after discardPrefix_computes natWords_computes).pair
    (after extractPrefix_computes natWords_computes)) divWords_computes
  proof

theorem ratio_eq (m j : ℕ) :
    ratio (pairBits (m.bits,j.bits)) = BinaryRational.encode ((j:ℚ)/m) := by
  rw [ratio,discardPrefix_pairBits,extractPrefix_pairBits,natWords_bits,natWords_bits,divWords_pair]

noncomputable def grid (u : Word) :=
  walk ratio (UnaryResources.lengthBits u) (indices (true :: u))

noncomputable def grid_machine : PolyComputes grid :=
  walk_machine ratio_machine UnaryResources.lengthBits_computes
    (after (WordOperations.prefix_computes true) indices_machine)

theorem grid_eq (m : ℕ) :
    grid (List.replicate m true) =
      WordList.encode ((List.range (m+1)).map fun j : ℕ => BinaryRational.encode ((j:ℚ)/m)) := by
  rw [grid,UnaryResources.lengthBits_eq,indices_eq,List.length_cons,List.length_replicate]
  exact walk_eq _ _ _ (fun j _ => ratio_eq m j)

end Polylog.Exact.Compile
