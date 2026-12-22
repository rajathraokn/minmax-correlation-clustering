import Polylog.MachineDet

/-! No rectangular matrix multiplication is needed. Store the columns
of T as a list of words. Pairwise dot products yield TᵀT, and a single
extra pass with c yields Tᵀc. Neither axis needs padding. -/
namespace Polylog.Exact.SavedBird
open UnitBox (Word)
open Matrix OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open RationalMatrix

def gramInput (x : Word) := pairBits (extractPrefix x,extractPrefix x)
noncomputable def normal (x : Word) :=
  pairBits (WordList.mapWith rightRowOp (gramInput x),rightRowOp x)

noncomputable def gramInput_machine : PolyComputes gramInput :=
  extractPrefix_computes.pair extractPrefix_computes

attribute [local irreducible] WordList.mapWith rightRowOp pairBits

noncomputable def normal_machine : PolyComputes normal :=
  PolyComputes.pair (f := WordList.mapWith rightRowOp ∘ gramInput) (g := rightRowOp)
    (gramInput_machine.comp mulMap_computes) rightRowOp_computes

variable {m n : ℕ} (u : Fin n → Fin m → ℚ) (v : Fin m → ℚ)

def columns := WordList.encode (List.ofFn fun j => rowEncode (u j))

theorem dot_columns :
    rightRowOp (pairBits (columns u,rowEncode v)) =
      rowEncode (fun j => ∑ i, v i * u j i) := by
  simp only [rightRowOp,Function.comp_apply,swapWords,extractPrefix_pairBits,
    discardPrefix_pairBits,columns,WordList.mapWith_ofFn,dotListsWords_ofFn]
  exact (rowEncode_eq _).symm

def normalPair :=
  pairBits (encode (Matrix.of fun j k => ∑ i, u j i * u k i),
    rowEncode (fun j => ∑ i, v i * u j i))

attribute [local irreducible] encode

theorem normal_result :
    normal (pairBits (columns u,rowEncode v)) = normalPair u v := by
  rw [normal,gramInput,extractPrefix_pairBits,dot_columns,normalPair]
  apply congrArg pairBits
  refine Prod.ext ?_ rfl
  change WordList.mapWith rightRowOp (pairBits (columns u,columns u)) = encode _
  rw [columns,WordList.mapWith_ofFn,encode]
  exact congrArg WordList.encode (congrArg List.ofFn (funext fun j => dot_columns u (u j)))

end Polylog.Exact.SavedBird
