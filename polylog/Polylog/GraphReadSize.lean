import Polylog.LevelHitSize

/-! Read both size parameters from the actual input length. The height bound covers both stored weights on every ordered vertex pair, including hard pairs. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

theorem input_height (q : ℚ) : Height (BinaryRational.encode q).length q := by
  have h := Fund.Packed.Numeric.input_bits q
  refine ⟨h.2,?_⟩
  have mul : |q| * (q.den:ℚ) = (q.num.natAbs:ℚ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ q.den)]
  have den : (1:ℚ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  have le : |q| ≤ (q.num.natAbs:ℚ) := by
    rw [← mul]
    exact le_mul_of_one_le_right (abs_nonneg _) den
  change |q| ≤ 2^(Fund.Packed.rational q).length
  exact le.trans (by exact_mod_cast h.1)

theorem member_length {V : Type} (f : V → Word) (l : List V) {v : V} (h : v ∈ l) :
    (f v).length ≤ (listKey f l).length :=
  WordList.length_member_le_encode (List.mem_map.mpr ⟨v,h,rfl⟩)

variable {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V) [DecidableRel G.hard]

theorem graph_vertices : G.verts.card ≤ (graph c G).length := by
  have h := WordList.length_le_encode (G.verts.sort.map (site c G))
  rw [List.length_map,Finset.length_sort] at h
  exact h

theorem graph_height : Units.InputHeight G (graph c G).length := by
  intro u hu v hv
  have a := member_length (site c G) G.verts.sort ((Finset.mem_sort ..).mpr hu)
  have b := member_length (weight c G u) G.verts.sort ((Finset.mem_sort ..).mpr hv)
  change (weight c G u v).length ≤ (links c G u).length at b
  rw [site,pairBits_length,pairBits_length] at a
  rw [weight,pairBits_length,pairBits_length] at b
  dsimp only at a b
  constructor
  · apply (input_height _).mono
    change _ ≤ (listKey (site c G) G.verts.sort).length
    omega
  · apply (input_height _).mono
    change _ ≤ (listKey (site c G) G.verts.sort).length
    omega

end Polylog.Exact.LevelBits
