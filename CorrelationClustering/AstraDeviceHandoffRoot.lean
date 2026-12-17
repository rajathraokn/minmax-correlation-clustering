import CorrelationClustering.AstraDeviceClockRoot
import CorrelationClustering.AstraBoxWireGraph

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox
variable {n : ℕ}

theorem handoff_packet (G : SignedGraph (Fin n)) (r B : ℕ)
    (hb : B ≤ (List.finRange n).length) :
    let vs := List.finRange n
    let rs := rows vs G.pos G.neg B r
    denseRoutine vs r rs = boxRoutine vs r rs := by
  intro vs rs
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have nd := List.nodup_finRange n
  have sm := rows_small all nd G.pos G.neg B r hb
  calc
    _ = liveRoutine vs r rs := by
      simp only [denseRoutine,liveRoutine,densePacket_eq _ _ _ sm,rs]
    _ = scalarRoutine vs r rs := (livePacket_spec _ all _ _ (dimensions _ G.pos G.neg r B)
      sm (budget_width all nd G.pos G.neg r B hb)).1
    _ = wordRoutine vs r rs := by
      simp only [scalarRoutine,wordRoutine,scalarPacket_eq _ _ _ sm,rs]
    _ = cramerRoutine vs r rs := (wordPacket_spec all nd G.pos G.neg r B hb).1
    _ = pivotRoutine vs r rs := (cramerPacket_spec all nd G.pos G.neg r B hb).1
    _ = _ := by
      rw [pivotRoutine_eq]
      exact (box_packet_eq all nd G.pos G.neg B r hb).symm

theorem handoff_trials (G : SignedGraph (Fin n)) (r k : ℕ) (hk : k ≤ n) :
    let vs := List.finRange n
    trials (denseRoutine vs r) G.pos G.neg k = trials (boxRoutine vs r) G.pos G.neg k := by
  intro vs
  have one (B : ℕ) (hb : B ≤ n) :
      trial (denseRoutine vs r) G.pos G.neg B = trial (boxRoutine vs r) G.pos G.neg B := by
    have le : B ≤ vs.length := by simpa [vs] using hb
    simp only [trial,(generate_spec vs G.pos G.neg B r).1,handoff_packet G r B le,vs]
  induction k with
  | zero => exact one _ hk
  | succ k ih => simp only [trials,ih (by omega),one _ hk]

def handoffOffer (G : SignedGraph (Fin n)) (r : ℕ) :=
  (searchDB (reload G r).1 r (reload_aligned G r) n le_rfl).1

theorem handoff_pick (G : SignedGraph (Fin n)) (r : ℕ) :
    let vs := List.finRange n
    let pick := selectJob (numberJobs (graphKeys vs G.pos G.neg r n))
    (handoffOffer G r).map view = pick.map (fun a =>
      (a.1,asSolver (boxRoutine vs r) (rows vs G.pos G.neg a.1 r))) := by
  intro vs pick
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have nd := List.nodup_finRange n
  have le : n ≤ vs.length := by simp [vs]
  have h := congrArg Prod.fst (searchDB_eq (reload G r).1 r (reload_aligned G r) n le_rfl)
  unfold pick
  rw [graph_number,(graph_route all nd G.pos G.neg r n le).1]
  exact h.trans ((readTrials_spec G r n le_rfl).1.trans
    ((measuredTrials_spec all nd G.pos G.neg r n le).1.trans
    (congrArg Prod.fst (handoff_trials G r n le_rfl))))

theorem handoff_chart (r : ℕ) (w : Query (Fin n))
    (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (eq : values w = pointTable (List.finRange n) r x) :
    sapData r w = List.ofFn x := by
  have same : canopyChart r w = x := by
    funext i
    let j := (boxCols (List.finRange n) r).get i
    change values w j.1 = x i
    rw [eq,pointTable,dif_pos j.2]
    apply congrArg x
    apply Fin.ext
    exact List.idxOf_getElem (List.nodup_dedup _) _ _
  rw [sapData,same]

theorem handoff_reply (G : SignedGraph (Fin n)) (r : ℕ) (t out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ handoffOffer G r = none) ∨
    ∃ a : Offer n r, ∃ x : Fin (boxCols vs r).length → ℚ,
      out = UnitBox.wirePair (pointWord a.B x) t ∧ handoffOffer G r = some a ∧
      a.B ≤ n ∧ values a.read = pointTable vs r x ∧ sapData r a.read = List.ofFn x := by
  intro vs
  have eq := handoff_pick G r
  dsimp only at eq
  rcases addressed_graph G r with ⟨no,_⟩ | ⟨B,hB,pick,_⟩
  · rw [WireResult,no] at run
    rw [no,Option.map_none] at eq
    exact Or.inl ⟨run,Option.map_eq_none_iff.mp eq⟩
  rw [WireResult,pick] at run
  obtain ⟨x,rfl,hx⟩ := run
  rw [pick,Option.map_some] at eq
  obtain ⟨a,ha,same⟩ := Option.map_eq_some_iff.mp eq
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have le : B ≤ vs.length := by simpa [vs] using hB
  have ok := pick
  unfold selectJob at ok
  have hit := List.find?_some ok
  have yes := (answer_spec _).mp hit
  have e := point_table all (List.nodup_finRange n) G.pos G.neg B r le yes x hx
  have b : a.B = B := congrArg Prod.fst same
  have v : values a.read = pointTable vs r x := (congrArg Prod.snd same).trans e.symm
  exact Or.inr ⟨a,x,by rw [b]; rfl,ha,b.le.trans hB,v,handoff_chart r a.read x v⟩

theorem handoff_mask (n : ℕ) : packedMask (rootSet n) = clockBase n := by
  have e (i : Fin n) : maskBit (rootSet n) i = true :=
    (maskBit_iff _ _).mpr (List.mem_toFinset.mpr (List.mem_finRange i))
  simp only [packedMask,funext e,List.map_const',List.length_finRange,clockBase]

def handoffStart (n r : ℕ) (a : Offer n r) : BarkState n :=
  if n = 0 then .halt (barkVec (n := n) id)
  else if a.B = 0 then .halt (barkVec (Mix.zero (List.finRange n) a.read).1)
  else .call a.B (startWord n r).1.1 r (rootSet n) 1 (startWord n r).1.2 (sapSame a.read) []

theorem handoff_start (G : SignedGraph (Fin n)) (r : ℕ) :
    barkInitial G r = ((handoffOffer G r).map (handoffStart n r)).getD
      (.halt (barkVec (n := n) id)) := by
  unfold barkInitial
  rw [Subsingleton.elim (binaryEq n) (inferInstance : DecidableEq (Fin n))]
  unfold barkStart handoffOffer
  cases (searchDB (reload G r).1 r (reload_aligned G r) n le_rfl).1 <;> rfl

def handoffFrame (n r : ℕ) (head : Tape) :=
  UnitBox.wirePair (clockBase n) (UnitBox.wirePair (stateTicks r) (UnitBox.wirePair head []))

def handoffCall (n s : ℕ) (budget scale row : Tape) :=
  handoffFrame n (s+1) (false :: true ::
    UnitBox.wirePair (UnitBox.wirePair budget (stateTicks s))
      (UnitBox.wirePair (UnitBox.wirePair (1:ℕ).bits scale)
        (UnitBox.wirePair (stateFlags (clockBase n)) row)))

theorem handoff_positive (G : SignedGraph (Fin n)) (s : ℕ) (hn : 0 < n)
    (a : Offer n (s+1)) (ha : handoffOffer G (s+1) = some a) (hb : a.B ≠ 0) :
    clockInput G (s+1) = handoffCall n s a.B.bits (stateTicks ((rootA n (s+1))^2))
      (UnitBox.wireRow (sapData (s+1) a.read)) := by
  rw [clockInput,handoff_start,ha,Option.map_some,Option.getD_some,handoffStart,
    if_neg (by omega),if_neg hb,(startWord_spec n (s+1)).1]
  unfold handoffCall handoffFrame
  rw [← handoff_mask]
  rfl

def handoffStop (n r : ℕ) (v : List ℕ) :=
  handoffFrame n r (true :: true :: true :: stateIds v)

theorem handoff_stop (G : SignedGraph (Fin n)) (r : ℕ) (v : List ℕ)
    (h : barkInitial G r = .halt v) : clockInput G r = handoffStop n r v := by
  rw [clockInput,h]
  rfl

def handoffZero (n r : ℕ) (f : ℕ → ℚ) :=
  let vs := List.finRange n
  let w : Query (Fin n) := fun c => (f (colAddress vs r c),0)
  handoffStop n r (barkVec (Mix.zero vs w).1)

theorem handoff_zero (G : SignedGraph (Fin n)) (r : ℕ) (hn : 0 < n)
    (a : Offer n r) (ha : handoffOffer G r = some a) (hb : a.B = 0)
    (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (e : values a.read = pointTable (List.finRange n) r x) :
    clockInput G r = handoffZero n r (pointAt x) := by
  let vs := List.finRange n
  let w : Query (Fin n) := fun c => (pointAt x (colAddress vs r c),0)
  have same : values a.read = values w := e.trans (point_address r x).symm
  have lab : (Mix.zero vs a.read).1 = (Mix.zero vs w).1 := by
    simp only [Mix.zero,readMatrix_eq (fun i => List.mem_finRange i),same,vs]
  apply handoff_stop
  rw [handoff_start,ha,Option.map_some,Option.getD_some,handoffStart,if_neg (by omega),if_pos hb]
  exact congrArg (fun f => BarkState.halt (barkVec f)) lab

def handoffTape (n r : ℕ) (out : Tape) :=
  let word := (UnitBox.wireSplit out).1
  match readPointWord word with
  | none => handoffStop n r (barkVec (n := n) id)
  | some (B,f) =>
    if n = 0 then handoffStop n r (barkVec (n := n) id)
    else if B = 0 then handoffZero n r f
    else match r with
    | 0 => handoffFrame n 0 (false :: false :: stateTicks n)
    | s+1 => handoffCall n s B.bits (stateTicks ((rootA n (s+1))^2))
        ((UnitBox.wireSplit word).2.tail)

theorem handoff_clock (G : SignedGraph (Fin n)) (r : ℕ) (t out : Tape)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    handoffTape n r out = clockInput G r := by
  rcases handoff_reply G r t out run with ⟨rfl,h⟩ | ⟨a,x,rfl,h,_,v,chart⟩
  · symm
    change clockInput G r = handoffStop n r (barkVec (n := n) id)
    apply handoff_stop
    rw [handoff_start,h]
    rfl
  simp only [handoffTape,UnitBox.wire_split,wire_point]
  symm
  by_cases hn : n = 0
  · rw [if_pos hn]
    apply handoff_stop
    rw [handoff_start,h,Option.map_some,Option.getD_some,handoffStart,if_pos hn]
  rw [if_neg hn]
  by_cases hb : a.B = 0
  · rw [if_pos hb]
    exact handoff_zero G r (by omega) a h hb x v
  rw [if_neg hb]
  cases r with
  | zero =>
    rw [clockInput,handoff_start,h,Option.map_some,Option.getD_some,handoffStart,if_neg hn,if_neg hb]
    rfl
  | succ s =>
    rw [handoff_positive G s (by omega) a h hb,chart]
    simp only [pointWord,UnitBox.wire_split,List.tail_cons]

theorem handoff_range (m d : ℕ) :
    ((List.range m).filter fun i => decide (i+1 ≤ d)).length = min d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : m+1 ≤ d <;> simp [h] <;> omega

def handoffExponent (n r : ℕ) := (rounds n - 1) / (r+2) + 1

theorem handoff_scale (n r : ℕ) (hn : 0 < n) :
    handoffExponent n r ≤ rounds n ∧
    (2:ℕ)^handoffExponent n r = rootA n r ∧ (rootA n r)^2 ≤ 4*n := by
  have cap : 2^n.log2 ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hn.ne'
  refine ⟨Nat.succ_le_succ (Nat.div_le_self _ _),rfl,?_⟩
  have h : n.log2 / (r+2) * 2 ≤ n.log2 :=
    (Nat.mul_le_mul_left _ (show 2 ≤ r+2 by omega)).trans (Nat.div_mul_le_self _ _)
  rw [rootA,pow_succ' 2 (n.log2 / (r+2)),mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans cap)

def handoffInput (n : ℕ) (out : Tape) := UnitBox.wirePair (clockBase n) out

theorem handoff_cap (G : SignedGraph (Fin n)) (s : ℕ) (hn : 2 ≤ n)
    (out : Tape) (run : WireResult (graphKeys (List.finRange n) G.pos G.neg (s+1) n) [] out)
    (pos : (UnitBox.wireSplit (UnitBox.wireSplit out).1).1 ≠ []) :
    (handoffInput n out).length ≤ clockCap n (s+1) := by
  rcases handoff_reply G (s+1) [] out run with ⟨rfl,_⟩ | ⟨a,x,rfl,h,_,_,chart⟩
  · rw [UnitBox.wire_split] at pos
    exact (pos rfl).elim
  have hb : a.B ≠ 0 := by
    intro hz
    simp only [pointWord,UnitBox.wire_split,hz] at pos
    exact pos (by simp)
  have cap := (clock_cap G (s+1) hn).1
  rw [handoff_positive G s (by omega) a h hb,chart] at cap
  simp only [handoffCall,handoffFrame,handoffInput,pointWord,state_pair,List.length_cons,
    List.length_nil] at cap ⊢
  omega

def handoffCost (T U : Polynomial ℕ) (n r : ℕ) :=
  T.eval (clockCap n r) + clockCost U n r

theorem handoff_rate (T U : Polynomial ℕ) (n : ℕ) (ε : ℝ) (he : 0 < ε) (hn : 2 ≤ n) :
    let r := ⌈4/ε⌉₊
    handoffCost T U n r ≤ ((clockStages r+3)*(T+U).eval 678) *
      n^(800360*⌈1/ε⌉₊*(14*(T+U).natDegree)) := by
  intro r
  have cap := clock_power (T+U) n ε he hn
  rw [Nat.mul_assoc (clockStages r+3)]
  apply le_trans _ (Nat.mul_le_mul_left _ cap)
  rw [handoffCost,clockCost,Polynomial.eval_add,show clockStages r+3 = clockStages r+2+1 by omega,
    Nat.succ_mul (clockStages r+2),Nat.add_comm (T.eval (clockCap n r))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

#print axioms handoff_packet
#print axioms handoff_trials
#print axioms handoff_pick
#print axioms handoff_chart
#print axioms handoff_reply
#print axioms handoff_mask
#print axioms handoff_start
#print axioms handoff_positive
#print axioms handoff_stop
#print axioms handoff_zero
#print axioms handoff_clock
#print axioms handoff_range
#print axioms handoff_scale
#print axioms handoff_cap
#print axioms handoff_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
