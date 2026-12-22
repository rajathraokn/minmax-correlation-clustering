import Polylog.FillLog

/-! Fix the accuracy parameter before reading the graph. Use only a
polynomial in the vertex count as the cap for writing the grid. -/
namespace Polylog.Exact.Fill
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open Work Motion

noncomputable def mesh_bits (b : ℕ) (hb : 0 < b) :
    BitNat.Computes (fun x => (chooseScale x.length b).meshSize) := by
  have two : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  let l := twice_machine 2
  let j := after l (twice_machine (2^b))
  let n := BitNat.length l
  let r := BitNat.power (BitNat.literal 2) j
  let power := BitNat.power (BitNat.literal (2^24)) (Compile.prepend true j)
  let z := BitNat.times (BitNat.times (BitNat.literal 4) power)
    (BitNat.times (BitNat.times (BitNat.literal 4800) n) r)
  let units := BitNat.times (BitNat.times (BitNat.literal (10^5)) n) z
  let w := BitNat.power (BitNat.literal 2) l
  let d := BitNat.square (BitNat.square w)
  let m := BitNat.times (BitNat.times (BitNat.literal 2) units)
    (BitNat.times w (BitNat.plus d (BitNat.literal 1)))
  simpa only [BitNat.Computes,List.length_cons,twice_eq two,twice_eq (by decide : 1 < 2),
    chooseScale,Scale.meshSize,resolution,Motion.units,Scale.bound,Scale.Z,Scale.R,Scale.J,
    Graph.level] using m

noncomputable def cap (b : ℕ) : Polynomial ℕ := (4*Polynomial.X)^(2^b+157)

theorem mesh_cap (b : ℕ) (hb : 0 < b) (n : ℕ) :
    (chooseScale n b).meshSize ≤ (cap b).eval n := by
  rw [cap,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  by_cases hn : 0 < n
  · exact Scale.mesh_polynomial hn hb
  · have eq : n = 0 := by omega
    simp [eq,chooseScale,Scale.meshSize,resolution,Motion.units,Graph.level]

noncomputable def meshWord (b : ℕ) (x : Word) :=
  run reach (chooseScale x.length b).meshSize.bits ((PolynomialCounter.choose (cap b)).word x)

noncomputable def mesh_machine (b : ℕ) (hb : 0 < b) : PolyComputes (meshWord b) :=
  run_machine reach_machine (mesh_bits b hb) (PolynomialCounter.choose (cap b)).computes

theorem mesh_eq (b : ℕ) (hb : 0 < b) (x : Word) :
    meshWord b x = List.replicate (chooseScale x.length b).meshSize true := by
  apply reach_eq
  rw [PolynomialCounter.word_length]
  exact mesh_cap b hb _

end Polylog.Exact.Fill
