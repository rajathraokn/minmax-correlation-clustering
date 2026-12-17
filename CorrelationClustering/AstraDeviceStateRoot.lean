import CorrelationClustering.AstraDeviceBoleRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox
variable {n : ℕ}

theorem state_pair (a b : Tape) : (UnitBox.wirePair a b).length = 2*a.length+1+b.length := by
  induction a with
  | nil => simp [UnitBox.wirePair,Nat.add_comm]
  | cons x a ih =>
    change (true::x::UnitBox.wirePair a b).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]
    omega

def stateWords : List Tape → Tape
  | [] => []
  | x::xs => true :: UnitBox.wirePair x (stateWords xs)

theorem state_words (xs : List Tape) :
    (stateWords xs).length = 2*(xs.map List.length).sum + 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stateWords,List.length_cons,state_pair,ih,List.map_cons,List.sum_cons,List.length_cons]
    omega

def stateTicks (i : ℕ) := stateWords (List.replicate i [])

theorem state_ticks (i : ℕ) : (stateTicks i).length = 2*i := by
  simp [stateTicks,state_words]

def stateFlags (bs : Tape) := stateWords (bs.map fun b => [b])

theorem state_flags (bs : Tape) : (stateFlags bs).length = 4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (true::UnitBox.wirePair [b] (stateFlags bs)).length = _
    simp only [List.length_cons,state_pair,List.length_nil,ih]
    omega

def stateBegin (r : ℕ) (f : BarkFrame n) :=
  UnitBox.wirePair (UnitBox.wirePair f.B.bits (stateTicks f.s)) (UnitBox.wirePair (UnitBox.wirePair f.K.bits (stateTicks f.Z))
    (UnitBox.wirePair (stateFlags (packedMask f.S)) (UnitBox.wireRow (sapData r f.w))))

theorem state_begin (r : ℕ) (f : BarkFrame n) : (stateBegin r f).length = rindInput r f := by
  have len : (packedMask f.S).length = n := by simp [packedMask]
  simp only [stateBegin,state_pair,state_ticks,state_flags,len,rindInput,sapWire,Nat.size_eq_bits_len]
  omega

def stateMasks (ps : List (Finset (Fin n))) := stateWords (ps.map fun P => stateFlags (packedMask P))

theorem state_masks (ps : List (Finset (Fin n))) :
    (stateMasks ps).length = ps.length*(8*n+2) := by
  induction ps with
  | nil => simp [stateMasks,stateWords]
  | cons P ps ih =>
    have len : (packedMask P).length = n := by simp [packedMask]
    change (true::UnitBox.wirePair (stateFlags (packedMask P)) (stateMasks ps)).length = _
    rw [List.length_cons,state_pair,state_flags,len,ih,List.length_cons,Nat.succ_mul ps.length]
    omega

def stateIds (v : List ℕ) := stateWords (v.map fun i => true :: i.bits)

theorem state_ids (v : List ℕ) : (stateIds v).length = rindIds v := by
  simp only [stateIds,rindIds,state_words,List.length_map,List.map_map,Function.comp_def,
    List.length_cons,Nat.size_eq_bits_len]

def stateReplies (ys : List (List ℕ)) := stateWords (ys.map stateIds)

theorem state_replies (ys : List (List ℕ)) : (stateReplies ys).length = rindWords ys := by
  simp only [stateReplies,state_words,List.length_map,List.map_map,Function.comp_def,
    state_ids,rindWords]

theorem state_prefix (f : BarkFrame n) (ys zs : List (List ℕ)) (eq : ys ++ zs = f.answers) :
    rindWords ys ≤ rindWords f.answers ∧ zs.length ≤ n := by
  have len : f.answers.length ≤ n := by
    have h : f.ds.length ≤ n := (crown_keys f.get f.S f.m f.p.1 f.p.2.1 f.k f.M).2.2
    simpa [BarkFrame.answers,crownLabels] using h
  rw [← eq,List.length_append] at len
  rw [← eq,rindWords,rindWords,List.map_append,List.sum_append,List.length_append]
  omega

def stateRoom (G : SignedGraph (Fin n)) (r : ℕ) := ((binaryWork G r)^6)^2

theorem state_room (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    n^2 ≤ stateRoom G r ∧ r ≤ stateRoom G r ∧ n ≤ stateRoom G r := by
  obtain ⟨le,hr,_⟩ := sap_room G r hn
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  have x : (binaryWork G r)^2 ≤ stateRoom G r := by
    rw [stateRoom,← pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  refine ⟨(Nat.pow_le_pow_left le 2).trans ?_,hr.trans x,le.trans x⟩
  rw [stateRoom,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right pos (by decide)

def stateBatch (r : ℕ) (f : BarkFrame n) (ps : List (Finset (Fin n))) (ys : List (List ℕ)) :=
  UnitBox.wirePair (stateBegin r f) (UnitBox.wirePair (stateMasks ps) (stateReplies ys))

theorem state_batch (G : SignedGraph (Fin n)) (r i : ℕ) (hn : 2 ≤ n) (f : BarkFrame n)
    (ps : List (Finset (Fin n))) (ys zs : List (List ℕ)) (ctx : RindFrame r i f)
    (eq : ys ++ zs = f.answers) (len : ps.length ≤ zs.length) :
    (stateBatch r f ps ys).length ≤ 160*stateRoom G r := by
  obtain ⟨le,z⟩ := state_prefix f ys zs eq
  have bound : rindReply r f f.answers ≤ 128*stateRoom G r := (rind_input G hn r i f ctx).2
  obtain ⟨sq,_,size⟩ := state_room G r hn
  have cap := Nat.mul_le_mul_right (8*n+2) (len.trans z)
  rw [mul_add n,mul_left_comm n 8,← pow_two] at cap
  rw [stateBatch,state_pair,state_pair,state_begin,state_masks,state_replies]
  unfold rindReply at bound
  omega

def stateCont (r : ℕ) : BarkCont n → Tape
  | .light f ps ys => true :: stateBatch r f ps ys
  | .heavy f ys => false :: stateBatch r f [] ys

def stateStack (r : ℕ) (st : List (BarkCont n)) := stateWords (st.map (stateCont r))

theorem state_stack (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (st : List (BarkCont n)) (v : List ℕ) (safe : RindStack r st v) (saved : BoleStack r st) :
    st.length ≤ r ∧ (stateStack r st).length ≤ st.length*(320*stateRoom G r + 4) := by
  induction st generalizing v with
  | nil => simp [stateStack,stateWords]
  | cons c st ih =>
    rw [BoleStack] at saved
    have d := saved.1.2.2.1
    have row : (stateCont r c).length ≤ 160*stateRoom G r + 1 ∧
        RindStack r st (barkVec (boleFrame c).result.1) := by
      cases c with
      | light f ps ys =>
        obtain ⟨ctx,eq,rest⟩ := safe
        refine ⟨?_,rest⟩
        rw [stateCont,List.length_cons]
        exact Nat.add_le_add_right (state_batch G r _ hn f ps ys _ ctx eq
          (by simp [crownLabels])) _
      | heavy f ys =>
        obtain ⟨eq,_,_,rest⟩ := safe
        refine ⟨?_,rest⟩
        rw [stateCont,List.length_cons]
        exact Nat.add_le_add_right (state_batch G r _ hn f [] ys [] saved.1
          (by simpa using eq) (by simp)) _
    have tail := (ih _ row.2 saved.2).2
    have one := row.1
    change st.length + 1 ≤ r ∧
      (true :: UnitBox.wirePair (stateCont r c) (stateStack r st)).length ≤
        (st.length+1)*(320*stateRoom G r+4)
    rw [List.length_cons,state_pair,Nat.add_mul st.length 1,one_mul]
    constructor <;> omega

def StateValue : BarkState n → Prop
  | .done v _ | .halt v => ∃ g : Fin n → Fin n, v = barkVec g
  | _ => True

theorem state_value (x : BarkState n) (ok : StateValue x) : StateValue (barkStep x).1 := by
  cases x with
  | halt v => exact ok
  | call B k s S K Z a st =>
    cases s with
    | zero => exact ⟨id,rfl⟩
    | succ s => trivial
  | feed f ps ys st =>
    cases ps with
    | cons => trivial
    | nil =>
      rw [barkStep]
      split
      · trivial
      · exact ⟨_,rfl⟩
  | done v st =>
    cases st with
    | nil => exact ok
    | cons c st =>
      cases c with
      | light => trivial
      | heavy => exact ⟨_,rfl⟩

theorem state_reach (G : SignedGraph (Fin n)) (r i : ℕ) : StateValue (rindAt G r i) := by
  induction i with
  | zero =>
    suffices ∀ [DecidableEq (Fin n)] (db : List (Read.Block n)) (h : aligned db r),
        StateValue (barkStart db r h) from
      @this (binaryEq n) (reload G r).1 (reload_aligned G r)
    intro inst db h
    unfold barkStart
    cases (searchDB db r h n le_rfl).1 with
    | none => exact ⟨id,rfl⟩
    | some a =>
      by_cases hn : n = 0
      · simp only [hn,if_true]
        exact ⟨id,rfl⟩
      by_cases hz : a.B = 0
      · simp only [hn,hz,if_false,if_true]
        exact ⟨_,rfl⟩
      simp only [hn,hz,if_false]
      trivial
  | succ i ih =>
    rw [rindAt,Function.iterate_succ_apply']
    exact state_value _ ih

theorem state_vector (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (g : Fin n → Fin n) : (stateIds (barkVec g)).length ≤ 6*stateRoom G r := by
  have le (xs : List (Fin n)) :
      (xs.map (fun i => (g i).val.size+1)).sum ≤ xs.length*(n+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have a : (g i).val.size ≤ (g i).val := Nat.size_le.mpr Nat.lt_two_pow_self
      have b := (g i).isLt
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have h := le (List.finRange n)
  rw [List.length_finRange,mul_add,mul_one,← pow_two] at h
  obtain ⟨sq,_,size⟩ := state_room G r hn
  simp only [state_ids,rindIds,barkVec,List.map_map,Function.comp_def,List.length_map,List.length_finRange]
  omega

/-- Two bits distinguish the two kinds of call and the scheduler. A third
bit distinguishes a return from a halted computation. -/
def stateHead (r : ℕ) : BarkState n → Tape
  | .call _ _ 0 _ _ _ _ _ => false :: false :: stateTicks n
  | .call B k (s+1) S K Z a _ => false :: true :: stateBegin r (⟨B,k,s,S,K,Z,a.dst⟩ : BarkFrame n)
  | .feed f ps ys _ => true :: false :: stateBatch r f ps ys
  | .done v _ => true :: true :: false :: stateIds v
  | .halt v => true :: true :: true :: stateIds v

theorem state_head (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (x : BarkState n)
    (safe : RindSafe r x) (ok : StateValue x) :
    (stateHead r x).length ≤ 160*stateRoom G r + 3 := by
  cases x with
  | call B k s S K Z a st =>
    cases s with
    | zero =>
      have h := (state_room G r hn).2.2
      rw [stateHead,List.length_cons,List.length_cons,state_ticks]
      omega
    | succ s =>
      let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
      have h : rindInput r f ≤ 128*stateRoom G r := (rind_input G hn r st.length f safe.1).1
      rw [stateHead,List.length_cons,List.length_cons,state_begin]
      unfold f at h
      omega
  | feed f ps ys st =>
    obtain ⟨ctx,eq,_⟩ := safe
    have le := state_batch G r _ hn f ps ys _ ctx eq (by simp [crownLabels])
    rw [stateHead,List.length_cons,List.length_cons]
    omega
  | done v st =>
    obtain ⟨g,rfl⟩ := ok
    have h := state_vector G r hn g
    simp only [stateHead,List.length_cons]
    omega
  | halt v =>
    obtain ⟨g,rfl⟩ := ok
    have h := state_vector G r hn g
    simp only [stateHead,List.length_cons]
    omega

theorem state_saved (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (x : BarkState n)
    (safe : RindSafe r x) (saved : BoleStack r (boleStack x)) :
    (stateStack r (boleStack x)).length ≤ r*(320*stateRoom G r + 4) := by
  have someValue : ∃ v, RindStack r (boleStack x) v := by
    cases x with
    | call _ _ _ _ _ _ _ _ | feed _ _ _ _ => exact ⟨_,safe.2.2⟩
    | done v st => exact ⟨v,safe⟩
    | halt v => exact ⟨v,trivial⟩
  obtain ⟨v,hv⟩ := someValue
  obtain ⟨le,cap⟩ := state_stack G r hn _ v hv saved
  exact cap.trans (Nat.mul_le_mul_right _ le)

def stateTape (r : ℕ) (x : BarkState n) :=
  UnitBox.wirePair (stateTicks r)
    (UnitBox.wirePair (stateHead r x) (stateStack r (boleStack x)))

theorem state_tape (G : SignedGraph (Fin n)) (r i : ℕ) (hn : 2 ≤ n) :
    (stateTape r (rindAt G r i)).length ≤ 656*(binaryWork G r)^14 := by
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  have safe := rind_safe G (by omega) r i
  have a := state_head G r hn _ safe (state_reach G r i)
  have b := state_saved G r hn _ safe (bole_saved G (by omega) r i)
  have u := (sap_room G r hn).2.1
  have v : stateRoom G r = (binaryWork G r)^12 := by rw [stateRoom,← pow_mul]
  have h : stateRoom G r ≤ (binaryWork G r)^14 :=
    v.le.trans (Nat.pow_le_pow_right pos (by decide))
  have s : r ≤ (binaryWork G r)^14 := u.trans (Nat.pow_le_pow_right pos (by decide))
  have t : r * stateRoom G r ≤ (binaryWork G r)^14 := by
    rw [v,show 14 = 2+12 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ u
  have p : 0 < (binaryWork G r)^14 := Nat.pow_pos pos
  rw [mul_add r,mul_left_comm r 320] at b
  rw [stateTape,state_pair,state_ticks,state_pair]
  clear safe
  omega

def stateCost (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((List.range (4*binaryWork G r)).map fun i =>
    T.eval (stateTape r (rindAt G r i)).length).sum

theorem state_work (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    stateCost T G r ≤ 4*T.eval 656 * (binaryWork G r)^(14*T.natDegree+1) := by
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  let t := fun i => T.eval (stateTape r (rindAt G r i)).length
  have sum (xs : List ℕ) :
      (xs.map t).sum ≤ xs.length * (T.eval 656 * (binaryWork G r)^(14*T.natDegree)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      have cap := state_tape G r i hn
      rw [show 14 = 7*2 from rfl,pow_mul] at cap
      have h := pricing_scale T cap (Nat.pow_pos pos)
      rw [← pow_mul,← Nat.mul_assoc] at h
      exact Nat.add_le_add ih h
  apply (sum (List.range (4*binaryWork G r))).trans
  rw [List.length_range,pow_succ]
  exact le_of_eq (by ring)

theorem state_rate (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + stateCost T G r : ℕ) : ℝ) ≤
      (9 + ((4*T.eval 656 : ℕ) : ℝ)) * ((n : ℝ)^(1600720/δ))^(14*T.natDegree+2)) := by
  apply zBranch_shape G ε he q (stateCost T G) (4*T.eval 656) (14*T.natDegree+2)
    (Nat.le_add_left _ _)
  intro r hn
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  exact (state_work T G r hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega)))

def stateClock (G : SignedGraph (Fin n)) (r : ℕ) :=
  UnitBox.wirePair (stateTicks (barkFuel n r)) (UnitBox.wirePair [] (stateTape r (barkInitial G r)))

theorem state_clock (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    binaryWork G r ≤ (stateClock G r).length ∧
    (stateClock G r).length ≤ 674*((n+524288)^(4445*r+22238))^14 := by
  let m := (n+524288)^(4445*r+22238)
  have size : (stateTape r (barkInitial G r)).length ≤ 656*(binaryWork G r)^14 :=
    state_tape G r 0 hn
  have cap : binaryWork G r ≤ m := binaryWork_le G r
  have a : 0 < m := by unfold m; positivity
  have b : m ≤ m^14 := Nat.le_self_pow (by decide) _
  have c := Nat.pow_le_pow_left cap 14
  rw [stateClock,state_pair,state_ticks,state_pair,List.length_nil,barkFuel]
  unfold m at *
  omega

theorem state_bound (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (hn : 2 ≤ n) :
    let r := ⌈4/ε⌉₊
    T.eval (stateClock G r).length ≤
      T.eval 674 * n^(800360*⌈1/ε⌉₊*(14*T.natDegree)) := by
  intro r
  have h := (state_clock G r hn).2
  rw [show 14 = 7*2 from rfl,pow_mul ((n+524288)^(4445*r+22238)) 7 2] at h
  have pos : 0 < ((n+524288)^(4445*r+22238))^7 := by positivity
  have b := pricing_scale T h pos
  rw [← pow_mul,← Nat.mul_assoc] at b
  apply b.trans
  rw [pow_mul n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (remove_offset hn ε he 4445 22238) _)

theorem state_next (G : SignedGraph (Fin n)) (r i : ℕ) :
    rindAt G r (i+1) = (barkStep (rindAt G r i)).1 := by
  rw [rindAt,Function.iterate_succ_apply']
  rfl

theorem state_halt (G : SignedGraph (Fin n)) (r : ℕ) :
    rindAt G r (barkFuel n r) = .halt (barkVec (indexedRun G r).1) := by
  rw [rindAt,bark_fuel]

theorem state_fold (G : SignedGraph (Fin n)) (r : ℕ) (step : Tape → Tape → Tape)
    (tick : ∀ i w, step (stateTape r (rindAt G r i)) w = stateTape r (rindAt G r (i+1)))
    (ws : List Tape) :
    ws.foldl step (stateTape r (barkInitial G r)) = stateTape r (rindAt G r ws.length) := by
  suffices ∀ i, ws.foldl step (stateTape r (rindAt G r i)) =
      stateTape r (rindAt G r (i + ws.length)) by
    simpa only [Nat.zero_add] using this 0
  induction ws with
  | nil => intro i; rfl
  | cons w ws ih =>
    intro i
    rw [List.foldl_cons,tick,ih,List.length_cons,show i + 1 + ws.length = i + (ws.length + 1) by omega]

theorem state_loop (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (step : Tape → Tape → Tape)
    (tick : ∀ i w, step (stateTape r (rindAt G r i)) w = stateTape r (rindAt G r (i+1))) :
    let ws : List Tape := List.replicate (barkFuel n r) []
    let run := fun us : List Tape => us.foldl step (stateTape r (barkInitial G r))
    run ws = stateTape r (.halt (barkVec (indexedRun G r).1) : BarkState n) ∧
      ∀ j, (run (ws.take j)).length ≤ 656*(stateClock G r).length^14 := by
  intro ws run
  constructor
  · rw [show run ws = _ from state_fold G r step tick ws]
    simp only [ws,List.length_replicate,state_halt]
  · intro j
    rw [show run (ws.take j) = _ from state_fold G r step tick (ws.take j)]
    exact (state_tape G r _ hn).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (state_clock G r hn).1 _))

#print axioms state_pair
#print axioms state_words
#print axioms state_ticks
#print axioms state_flags
#print axioms state_begin
#print axioms state_masks
#print axioms state_ids
#print axioms state_replies
#print axioms state_prefix
#print axioms state_room
#print axioms state_batch
#print axioms state_stack
#print axioms state_value
#print axioms state_reach
#print axioms state_vector
#print axioms state_head
#print axioms state_saved
#print axioms state_tape
#print axioms state_work
#print axioms state_rate
#print axioms state_clock
#print axioms state_bound
#print axioms state_next
#print axioms state_halt
#print axioms state_fold
#print axioms state_loop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
