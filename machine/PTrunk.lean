import PShell
import CorrelationClustering.AstraDeviceTrunkPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

def trunkRel (n u : ℕ) (xs : List ℚ) (x y : ℕ) :=
  decide (xs[squareIndex n x y]?.getD 0 ≤ (2 : ℚ)/(256*u : ℕ))

def trunkKey (n x u : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (BinaryRational.encode ((2 : ℚ)/(256*u : ℕ)),pairBits (n.bits,x.bits)),
    RationalArray.encode xs)

theorem trunk_test (n x y u : ℕ) (xs : List ℚ) :
    peripheryTest (pairBits (trunkKey n x u xs,y.bits)) = trunkRel n u xs x y := by
  simp only [peripheryTest,trunkKey,extractPrefix_pairBits,discardPrefix_pairBits]
  exact near_bit _ n y x xs

theorem trunk_none (n x u : ℕ) (xs : List ℚ) (a : List ℕ) :
    WordList.Find.run peripheryTest (pairBits (trunkKey n x u xs,addrWords a)) = [] ↔
      ¬ a.any (trunkRel n u xs x) = true := by
  rw [addrWords,WordList.Find.run_encode,BinaryOpeningActivity.optionEncode_nil_iff,
    List.find?_eq_none,List.any_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,trunk_test,
    not_exists,not_and]

def trunkContext (n u : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (n.bits,u.bits),RationalArray.encode xs)

noncomputable def trunkOp (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let c := extractPrefix v
  let q := BinaryRational.encode ((2 : ℚ)/(256*value (discardPrefix c) : ℕ))
  let t := pairBits (pairBits (q,pairBits (extractPrefix c,extractPrefix d)),discardPrefix v)
  let a := discardPrefix d
  if WordList.Find.run peripheryTest (pairBits (t,a)) = [] then true :: d else a

noncomputable def trunkOpProgram : PolyComputes trunkOp := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have u := NatOps.mul (const_computes (256 : ℕ).bits) (c.comp b)
  have q := RatOps.div (const_computes (BinaryRational.encode 2)) (RatOps.nat u)
  have t := (q.pair ((c.comp a).pair (b.comp a))).pair (a.comp b)
  have s := b.comp b
  have f := (t.pair s).comp (WordList.Find.run_computes peripheryTestProgram)
  have p := (f.comp isEmpty_computes).cond ((const_computes [true]).append b) s
  simpa only [trunkOp,Function.comp_def,value_bits,decide_eq_true_eq,List.cons_append,
    List.nil_append] using p

theorem trunk_op (n u : ℕ) (xs : List ℚ) (a : List ℕ) (i : ℕ) :
    WordList.Fold.operation trunkOp (trunkContext n u xs) (addrWords a) i.bits =
      addrWords (trunkStep (trunkRel n u xs) a i) := by
  have e := trunk_none n i u xs a
  unfold trunkKey at e
  simp only [WordList.Fold.operation,trunkOp,trunkContext,extractPrefix_pairBits,
    discardPrefix_pairBits,value_bits,e,trunkStep]
  cases a.any (trunkRel n u xs i) <;> rfl

theorem trunk_fold (n u : ℕ) (xs : List ℚ) (vs a : List ℕ) :
    (vs.map Nat.bits).foldl (WordList.Fold.operation trunkOp (trunkContext n u xs)) (addrWords a) =
      addrWords (vs.foldl (trunkStep (trunkRel n u xs)) a) := by
  induction vs generalizing a with
  | nil => rfl
  | cons i vs ih =>
    rw [List.map_cons,List.foldl_cons,trunk_op,ih,List.foldl_cons]

theorem trunk_budget (ws : List Tape) (ctx a : Tape) :
    (ws.foldl (WordList.Fold.operation trunkOp ctx) a).length ≤ (WordList.encode ws).length+a.length := by
  induction ws generalizing a with
  | nil => simp [WordList.encode]
  | cons w ws ih =>
    rw [List.foldl_cons,WordList.encode,WordList.length_cons]
    apply (ih _).trans
    simp only [WordList.Fold.operation,trunkOp,discardPrefix_pairBits]
    split
    · simp only [List.length_cons,pairBits_length]
      omega
    · omega

def trunkInput (bs : Tape) (u : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (flagWords bs,u.bits),RationalArray.encode xs)

noncomputable def trunkRun (x : Tape) :=
  let v := extractPrefix x
  let bs := extractPrefix v
  let ctx := pairBits (pairBits (WordList.lengthBits bs,discardPrefix v),discardPrefix x)
  let ws := WordList.reverse (selectVertices bs)
  let a := WordList.Fold.run trunkOp (2*Polynomial.X) (WordList.Fold.pack ws ctx [])
  WordList.lengthBits (cullUnique a)

noncomputable def trunkProgram : PolyComputes trunkRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := a.comp a
  have c := ((bs.comp WordList.lengthBits_computes).pair (a.comp b)).pair b
  have ws := (bs.comp selectProgram).comp WordList.reverse_computes
  have p := WordList.Fold.pack_computes ws c (const_computes [])
  have f := p.comp (WordList.Fold.run_computes trunkOpProgram (2*Polynomial.X))
  have h := (f.comp cullUniqueProgram).comp WordList.lengthBits_computes
  simpa only [trunkRun,Function.comp_def] using h

theorem trunk_run (bs : Tape) (u : ℕ) (xs : List ℚ) :
    trunkRun (trunkInput bs u xs) =
      (trunkPack bs.length u xs (flagPoints bs)).toFinset.card.bits := by
  let vs := (flagPoints bs).reverse
  let ctx := trunkContext bs.length u xs
  let ws := vs.map Nat.bits
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have e : WordList.reverse (addrWords (flagPoints bs)) = WordList.encode ws := by
    rw [addrWords,WordList.reverse_encode,← List.map_reverse]
  simp only [trunkRun,trunkInput,extractPrefix_pairBits,discardPrefix_pairBits,len,select_vertices,e]
  change WordList.lengthBits (cullUnique (WordList.Fold.run trunkOp (2*Polynomial.X)
    (WordList.Fold.pack (WordList.encode ws) ctx []))) = _
  rw [WordList.Fold.run_encode trunkOp (2*Polynomial.X) ctx [] ws (WordList.encode ws).length]
  · have eq : ws.foldl (WordList.Fold.operation trunkOp ctx) [] =
        addrWords (trunkPack bs.length u xs (flagPoints bs)) :=
      trunk_fold bs.length u xs vs []
    have inj : Function.Injective Nat.bits := fun i j h => by
      simpa only [value_bits] using congrArg value h
    rw [eq,addrWords,cull_unique,List.dedup_map_of_injective inj,WordList.lengthBits_encode,
      List.length_map,List.card_toFinset]
  · intro j
    apply (trunk_budget _ _ _).trans
    simpa only [List.length_nil,add_zero] using WordList.length_encode_take ws j
  · rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,WordList.Fold.length_pack]
    omega

theorem trunk_count (read : Query (Fin n)) (H : Finset (Fin n)) (u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    trunkRun (trunkInput (packedMask H) u (stretchRows (denseRows read))) = Q.card.bits := by
  intro vs get Q
  have len : (packedMask H).length = n := by simp [packedMask]
  rw [trunk_run,len,flag_points,(trunk_pack read H u).1,Finset.card_image_of_injective _ Fin.val_injective]

#print axioms trunkRel
#print axioms trunkKey
#print axioms trunk_test
#print axioms trunk_none
#print axioms trunkContext
#print axioms trunkOp
#print axioms trunkOpProgram
#print axioms trunk_op
#print axioms trunk_fold
#print axioms trunk_budget
#print axioms trunkInput
#print axioms trunkRun
#print axioms trunkProgram
#print axioms trunk_run
#print axioms trunk_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
