import Polylog.BalanceRun

/-! Map a rank producer over the pool. The producer receives only its own environment and the vertex name. -/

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
open ActiveBits (atMost atMost_eq atMost_machine)
open ScaleInput (add add_eq prod prod_eq)
open StripBits (plusQ plusQ_machine)
attribute [local irreducible] JointBits.mul JointBits.scale ProbeBits.leQ
attribute [local irreducible] productOf coefficient factorWord
open Shared.LP
open ScaleInput (node)
open LabelBits (book vector Capped)
open Tally (Below)
open BinaryRational (natWords natWords_computes natWords_bits)
open EpochBits (ratio ratio_machine ratio_eq)

section
noncomputable def prepareEntry (producer : Word → Word) (w : Word) :=
  let env := extractPrefix w
  let v := discardPrefix w
  let t := items env
  let r := producer (pairBits (accum env,v))
  coefficients t (balance t (context env) v) r

noncomputable def prepareEntry_machine {producer : Word → Word} (p : PolyComputes producer) :
    PolyComputes (prepareEntry producer) :=
  let t := after extractPrefix_computes items_computes
  let ledger := after extractPrefix_computes context_computes
  let r := after ((after extractPrefix_computes accum_computes).pair discardPrefix_computes) p
  let x := balance_machine t ledger discardPrefix_computes
  let m := coefficients_machine t x r
  m

noncomputable def populate (producer : Word → Word) (time ledger env pool : Word) :=
  walk (prepareEntry producer) (pack time ledger env) pool

noncomputable def populate_machine {producer a b c d : Word → Word} (p : PolyComputes producer)
    (t : PolyComputes a) (l : PolyComputes b) (e : PolyComputes c) (pool : PolyComputes d) :
    PolyComputes (fun w => populate producer (a w) (b w) (c w) (d w)) :=
  walk_machine (prepareEntry_machine p) (pack_computes t l e) pool
end

/-! The producer only has to supply correct rank lookups on the pool. The pool may be empty. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    {b : ℕ} {cap s : Ledger V} {producer : Word → Word} {env : Word}
    {S : Finset V} {h : I → V → ℕ} {key : I → Word}

def SuppliesRanks (producer : Word → Word) (env : Word) (key : I → Word)
    (S : Finset V) (h : I → V → ℕ) :=
  ∀ v ∈ S, Ranks key (fun i => h i v) (producer (pairBits (env,node v)))

theorem populate_ok (full : G.verts = Finset.univ) (ok : (chooseScale G.verts.card b).Valid)
    (last : Capped G b cap) (le : Below s cap) (pr : SuppliesRanks producer env key S h) :
    let A := chooseScale G.verts.card b
    let x := account s.entries s.payments A.R
    Profiles S h x (fun v => (1+discount A.R)*x v) key
      (populate producer (timing A) (book G s) env (setKey node S)) := by
  dsimp only
  refine ⟨fun v => producer (pairBits (env,node v)),?_,pr⟩
  simp only [populate,setKey,listKey,walk,WordList.mapWith_encode,List.map_map,
    Function.comp_def,prepareEntry,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,balance_eq full ok last le,coefficients_eq]
end

/-! Construct the complete chosen list on the actual schedule parameters. All prior ledger and graph data are read-only. -/

section
noncomputable def allocate (producer : Word → Word) (time ledger env pool keys : Word) :=
  chooseList (extractPrefix (accum time)) (discardPrefix (accum time))
    (populate producer time ledger env pool) keys

noncomputable def allocate_machine {producer a b c d e : Word → Word} (p : PolyComputes producer)
    (t : PolyComputes a) (l : PolyComputes b) (env : PolyComputes c)
    (pool : PolyComputes d) (keys : PolyComputes e) :
    PolyComputes (fun w => allocate producer (a w) (b w) (c w) (d w) (e w)) :=
  let u := after t accum_computes
  chooseList_machine (first u) (second u) (populate_machine p t l env pool) keys

theorem allocate_eq {V I : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    {b : ℕ} {cap s : Ledger V} {producer : Word → Word} {env : Word}
    {S : Finset V} {h : I → V → ℕ} {key : I → Word}
    (full : G.verts = Finset.univ) (ok : (chooseScale G.verts.card b).Valid)
    (last : Capped G b cap) (le : Below s cap) (pr : SuppliesRanks producer env key S h)
    (l : List I) :
    let A := chooseScale G.verts.card b
    allocate producer (timing A) (book G s) env (setKey node S) (listKey key l) =
      listKey (duo key Nat.bits) (Polylog.schedule S h l s.entries s.payments A.L A.R) := by
  let A := chooseScale G.verts.card b
  have ht := populate_ok full ok last le pr
  let d := List.replicate (128*A.L) true
  let m := List.replicate (32*A.R*A.L) true
  have exactSweep := sweep_eq d m l (discount A.R) ht
  have left : extractPrefix (accum (timing A)) = d := by
    rw [timing,accum_pack,extractPrefix_pairBits]
  have right : discardPrefix (accum (timing A)) = m := by
    rw [timing,accum_pack,discardPrefix_pairBits]
  dsimp only [allocate]
  rw [left,right]
  simpa only [d,m,List.length_replicate,Polylog.schedule,Polylog.ranks] using exactSweep
end

end Polylog.Exact.ScoreBits
