import PSweep
import CorrelationClustering.AstraDeviceSpoolCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

def spoolContext (k L : ℕ) (bs : Tape) (xs : List ℚ) :=
  pairBits (pairBits (trialList (2*k),L.bits),pairBits (flagWords bs,RationalArray.encode xs))

noncomputable def spoolOp (x : Tape) :=
  let v := extractPrefix x
  let a := discardPrefix (discardPrefix x)
  let t := extractPrefix a
  let us := selectVertices (extractPrefix (discardPrefix v))
  let row := discardPrefix (discardPrefix v)
  let idx := pairBits (WordList.lengthBits t,us)
  let z := pairBits (idx,pairBits (selectVertices t,row))
  let d := pairBits (pairBits ((1 : ℕ).bits,(2 : ℕ).bits),pairBits (extractPrefix v,z))
  sweepPack (pairBits (d,a))

noncomputable def spoolOpProgram : PolyComputes spoolOp := by
  have v := extractPrefix_computes
  have b := discardPrefix_computes
  have a := b.comp b
  have t := a.comp v
  have us := ((v.comp b).comp v).comp selectProgram
  have idx := (t.comp WordList.lengthBits_computes).pair us
  have z := idx.pair ((t.comp selectProgram).pair ((v.comp b).comp b))
  have d := (const_computes (pairBits ((1 : ℕ).bits,(2 : ℕ).bits))).pair ((v.comp v).pair z)
  have h := (d.pair a).comp sweepPackProgram
  simpa only [spoolOp,Function.comp_def] using h

theorem spool_step (k L : ℕ) (bs ts : Tape) (xs : List ℚ) (z w : Tape) (h : bs.length = ts.length) :
    WordList.Fold.operation spoolOp (spoolContext k L bs xs) (sweepState (ts,z)) w =
      sweepState (sweepRound (2*k) L bs ts xs z) := by
  rw [← sweep_pack _ _ _ _ _ _ h]
  have len : WordList.lengthBits (flagWords ts) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,h]
  simp only [WordList.Fold.operation,spoolOp,spoolContext,sweepState,extractPrefix_pairBits,
    discardPrefix_pairBits,select_vertices,len,rectInput,vertexInput]

theorem spool_fold (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) (ws : List Tape) (z : Tape) :
    let bs := packedMask U
    let xs := stretchRows (denseRows read)
    let a := (packedMask T,z)
    ws.foldl (WordList.Fold.operation spoolOp (spoolContext k L bs xs)) (sweepState a) =
      sweepState (sweepRounds k L bs xs ws.length a) := by
  induction ws generalizing T z with
  | nil => rfl
  | cons w ws ih =>
    have h : (packedMask U).length = (packedMask T).length := by simp [packedMask]
    dsimp only
    rw [List.foldl_cons,spool_step _ _ _ _ _ _ _ h,List.length_cons,sweepRounds,sweep_round]
    exact ih _ _

def spoolInput (k L : ℕ) (bs ts : Tape) (xs : List ℚ) :=
  WordList.Fold.pack (trialList k) (spoolContext k L bs xs) (sweepState (ts,[false]))

noncomputable def spoolLimit : Polynomial ℕ := Polynomial.X + 24*(Polynomial.X+1)^3

noncomputable def spoolRun (x : Tape) := discardPrefix (WordList.Fold.run spoolOp spoolLimit x)

noncomputable def spoolProgram : PolyComputes spoolRun :=
  (WordList.Fold.run_computes spoolOpProgram spoolLimit).comp discardPrefix_computes

noncomputable def spoolMachine := onTapes spoolProgram

theorem spool_mask (bs : Tape) : (flagWords bs).length = 4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (true :: pairBits ([b],flagWords bs)).length = _
    rw [List.length_cons,pairBits_length,ih,List.length_cons]
    simp
    omega

theorem spool_loop (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) :
    let bs := packedMask U
    let ts := packedMask T
    let xs := stretchRows (denseRows read)
    spoolRun (spoolInput k L bs ts xs) = (sweepRounds k L bs xs k (ts,[false])).2 := by
  intro bs ts xs
  let ws : List Tape := List.replicate k []
  let ctx := spoolContext k L bs xs
  let a := sweepState (ts,[false])
  let c := (WordList.Fold.pack (WordList.encode ws) ctx a).length
  have ha : a.length = 2*(4*n)+1+1 := by
    simp [a,sweepState,pairBits_length,spool_mask,ts,packedMask]
  have hw : (WordList.encode ws).length = 2*k := trial_size k
  have hc : c = 2*(WordList.encode ws).length + 2*ctx.length + a.length + 2 :=
    WordList.Fold.length_pack _ _ _
  have bound (i : ℕ) :
      ((ws.take i).foldl (WordList.Fold.operation spoolOp ctx) a).length ≤ 24*(c+1)^3 := by
    have hj : (ws.take i).length ≤ c := by rw [List.length_take]; simp only [ws,List.length_replicate]; omega
    have hn : n ≤ c := by omega
    have hs := spool_stage read U T k L (ws.take i).length [false]
    rw [spool_fold read U T k L (ws.take i) [false],sweepState,pairBits_length,spool_mask,
      hs.1,hs.2,List.length_singleton]
    exact spool_cap hj hn
  have lim : 2*(WordList.encode ws).length+2*ctx.length+24*(c+1)^3+2 ≤ spoolLimit.eval c := by
    simp only [spoolLimit,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_one]
    omega
  change discardPrefix (WordList.Fold.run spoolOp spoolLimit
    (WordList.Fold.pack (WordList.encode ws) ctx a)) = _
  rw [WordList.Fold.run_encode spoolOp spoolLimit ctx a ws _ bound lim]
  unfold ctx a bs ts xs
  rw [spool_fold read U T k L ws [false],sweepState,discardPrefix_pairBits]
  simp only [ws,List.length_replicate]

theorem spool_grid (read : Query (Fin n)) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let U := grid.1.2
    let T := (indexedLight xs get U (256*u) M).1
    spoolRun (spoolInput k L (packedMask U) (packedMask T) (stretchRows (denseRows read))) =
      passRaw grid.2 := by
  intro xs get grid U T
  rw [spool_loop]
  exact sweep_grid read S m u L k M

#print axioms spoolContext
#print axioms spoolOp
#print axioms spoolOpProgram
#print axioms spool_step
#print axioms spool_fold
#print axioms spoolInput
#print axioms spoolLimit
#print axioms spoolRun
#print axioms spoolProgram
#print axioms spoolMachine
#print axioms spool_mask
#print axioms spool_loop
#print axioms spool_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
