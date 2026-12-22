import Polylog.MarchRun

/-! The state contains a suffix of the input and at most one pair per consumed key. Every rank, including the default for an empty range, is bounded by the supplied unary clocks. -/

namespace Polylog.Exact.ScoreBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open Fund.Packed (rational rational_eq rational_length)
open Fund.Packed.Numeric (scalars input_bits sumWords sum_machine sum_correct)
open BinaryRational (encode)
open JointBits (mul mul_machine mul_eq scale scale_machine scale_eq)
open ProbeBits (leQ leQ_machine leQ_eq)
open ReadBits (firstCode firstCode_machine firstCode_eq everyRow everyRow_machine everyRow_eq)
attribute [local irreducible] WordList.mapWith
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)

section
def rankRoom (N : ℕ) := pairLimit N (bagBound N (pairLimit N (9*N)))

noncomputable def rankSpace : Polynomial ℕ :=
  let n := Polynomial.X
  n + (2*n+1 + n*(2*(2*n+1+9*n)+2))

theorem rankSpace_eq (N : ℕ) : rankSpace.eval N = N + rankRoom N := by
  simp only [rankSpace,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one,rankRoom,pairLimit,bagBound]

variable {V I : Type} {S : Finset V} {D t : ℕ} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {env : Word} {select : Word → Word}

theorem rankState_size (l : List I) (n : ℕ) {N : ℕ}
    (keys : (listKey key l).length ≤ N) (clock : 8*t+D ≤ 9*N) :
    (rankState key (l.drop n) (((chooseRanks S D t h l x y).take n).reverse)).length ≤
      rankRoom N := by
  have count : l.length ≤ N := by
    rw [← List.length_map key]
    exact (WordList.length_le_encode _).trans keys
  have size := congrArg List.length (rank_keys S D t h l x y)
  rw [List.length_map] at size
  unfold rankState rankRoom
  apply pair_size
  · rw [listKey,List.map_drop]
    exact (WordList.length_encode_drop _ _).trans keys
  · apply ExtentBits.list_size
    · rw [List.length_reverse,List.length_take,size]
      exact (Nat.min_le_right ..).trans count
    · intro p hp
      have mem := List.mem_of_mem_take (List.mem_reverse.mp hp)
      have hk : p.1 ∈ l := by
        rw [← rank_keys S D t h l x y]
        exact List.mem_map.mpr ⟨p,mem,rfl⟩
      unfold duo
      apply pair_size
      · have member : key p.1 ∈ l.map key := List.mem_map.mpr ⟨p.1,hk,rfl⟩
        exact (WordList.length_member_le_encode member).trans keys
      · rw [Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (((rank_bound mem).trans clock).trans_lt Nat.lt_two_pow_self)
end

/-! A single word-list fold reads the original keys as a clock. The quadratic space bound depends only on the packed input length. -/

section
def initialRanks (keys : Word) := pairBits (keys,[])

noncomputable def rankLoop (select : Word → Word) (env keys : Word) :=
  WordList.Fold.run (chooseRank select) rankSpace (pack keys env (initialRanks keys))

noncomputable def rankLoop_machine {select a b : Word → Word} (m : PolyComputes select)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => rankLoop select (a w) (b w)) :=
  after (pack_computes keys env (keys.pair (const_computes [])))
    (WordList.Fold.run_computes (chooseRank_machine m) rankSpace)

variable {V I : Type} {S : Finset V} {D t : ℕ} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {env : Word} {select : Word → Word}

theorem rankLoop_eq (ok : Selects S D t h x y key env select) (l : List I)
    (room : 8*t+D ≤ 9*env.length) :
    rankLoop select env (listKey key l) = rankState key [] (chooseRanks S D t h l x y).reverse := by
  let init := rankState key l []
  let N := (pack (listKey key l) env init).length
  have clock : 8*t+D ≤ 9*N := by unfold N; rw [length_pack]; omega
  have keys : (listKey key l).length ≤ N := by unfold N; rw [length_pack]; omega
  change WordList.Fold.run (chooseRank select) rankSpace
    (pack (WordList.encode (l.map key)) env (rankState key l [])) = _
  rw [WordList.Fold.run_encode _ _ _ _ _ (rankRoom N)]
  · exact ranks_fold ok l
  · intro j
    rw [ranks_prefix ok]
    exact rankState_size l j keys clock
  · rw [rankSpace_eq]
    change 2*(listKey key l).length + 2*env.length + rankRoom N + 2 ≤ N + rankRoom N
    have le : 2*(listKey key l).length + 2*env.length + 2 ≤ N := by
      unfold N
      rw [length_pack]
      omega
    omega
end

/-! Reverse the output once to recover exactly the recursive order of the chosen windows. No distinctness or injectivity premise appears in this composition. -/

section
noncomputable def rankList (select : Word → Word) (env keys : Word) :=
  WordList.reverse (discardPrefix (rankLoop select env keys))

noncomputable def rankList_machine {select a b : Word → Word} (m : PolyComputes select)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => rankList select (a w) (b w)) :=
  after (second (rankLoop_machine m env keys)) WordList.reverse_computes

variable {V I : Type} {S : Finset V} {D t : ℕ} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {env : Word} {select : Word → Word}

theorem rankList_eq (ok : Selects S D t h x y key env select) (l : List I)
    (room : 8*t+D ≤ 9*env.length) :
    rankList select env (listKey key l) = listKey (duo key Nat.bits) (chooseRanks S D t h l x y) := by
  rw [rankList,rankLoop_eq ok l room,rankState,discardPrefix_pairBits]
  simp only [listKey,List.map_reverse,WordList.reverse_encode,List.reverse_reverse]
end

end Polylog.Exact.ScoreBits
