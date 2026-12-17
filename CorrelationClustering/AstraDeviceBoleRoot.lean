import CorrelationClustering.AstraDeviceKnotRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def boleFrame : BarkCont n → BarkFrame n
  | .light f _ _ | .heavy f _ => f

def BoleStack (r : ℕ) : List (BarkCont n) → Prop
  | [] => True
  | c::st => RindFrame r st.length (boleFrame c) ∧ BoleStack r st

def boleStack : BarkState n → List (BarkCont n)
  | .call _ _ _ _ _ _ _ st | .feed _ _ _ st | .done _ st => st
  | .halt _ => []

theorem bole_push (r : ℕ) (x : BarkState n) (ok : RindSafe r x)
    (h : BoleStack r (boleStack x)) : BoleStack r (boleStack (barkStep x).1) := by
  cases x with
  | halt => trivial
  | call B k s S K Z a st => cases s <;> exact h
  | done v st =>
    cases st with
    | nil => trivial
    | cons c st =>
      rw [boleStack,BoleStack] at h
      cases c <;> exact h.2
  | feed f ps ys st =>
    rw [RindSafe] at ok
    cases ps with
    | cons => exact ⟨ok.1,h⟩
    | nil =>
      rw [barkStep]
      split
      · exact ⟨ok.1,h⟩
      · exact h

theorem bole_saved (G : SignedGraph (Fin n)) (hn : 0 < n) (r i : ℕ) :
    BoleStack r (boleStack (rindAt G r i)) := by
  induction i with
  | zero =>
    suffices ∀ [DecidableEq (Fin n)] (db : List (Read.Block n)) (h : aligned db r),
        BoleStack r (boleStack (barkStart db r h)) from
      @this (binaryEq n) (reload G r).1 (reload_aligned G r)
    intro inst db h
    unfold barkStart
    cases (searchDB db r h n le_rfl).1 with
    | none => trivial
    | some a =>
      by_cases hz : a.B = 0 <;> simp [hn.ne',hz,boleStack,BoleStack]
  | succ i ih =>
    rw [rindAt,Function.iterate_succ_apply']
    exact bole_push r _ (rind_safe G hn r i) ih

/-- A merge occurs on the empty light suffix when no heavy call is needed,
or on the return to a suspended heavy continuation. -/
def boleSlot : BarkState n → Option (BarkFrame n × List (List ℕ) × List ℕ)
  | .feed f [] ys _ => if 1 < (f.h ys).2.card then none else some (f,ys,[])
  | .done v (.heavy f ys :: _) => some (f,ys,v)
  | _ => none

def boleReply (f : BarkFrame n) :=
  if 1 < (f.h f.answers).2.card then barkVec (f.heavy f.answers).1 else []

theorem bole_slot (r : ℕ) (x : BarkState n) (ok : RindSafe r x)
    (h : BoleStack r (boleStack x)) (f : BarkFrame n) (ys : List (List ℕ)) (v : List ℕ)
    (hit : boleSlot x = some (f,ys,v)) :
    ∃ st, RindFrame r st.length f ∧ ys = f.answers ∧ v = boleReply f ∧
      (knotStep x).1 = .done (barkVec f.result.1) st := by
  cases x with
  | call | halt => contradiction
  | feed a ps ws st =>
    cases ps with
    | cons => contradiction
    | nil =>
      obtain ⟨ctx,eq,_⟩ := ok
      simp only [crownLabels,List.map_nil,List.append_nil] at eq
      subst ws
      rw [boleSlot] at hit
      split at hit
      · contradiction
      · rename_i hn
        cases hit
        refine ⟨st,ctx,rfl,(if_neg hn).symm,?_⟩
        have ret := knot_return f
        rw [if_neg hn] at ret
        rw [knotStep,if_neg hn,ret]
  | done w st =>
    cases st with
    | nil => contradiction
    | cons c st =>
      cases c with
      | light => contradiction
      | heavy a ws =>
        rw [boleSlot] at hit
        cases hit
        rw [RindSafe,RindStack] at ok
        rw [boleStack,BoleStack] at h
        obtain ⟨rfl,hh,rfl,_⟩ := ok
        refine ⟨st,h.1,rfl,(if_pos hh).symm,?_⟩
        have ret := knot_return f
        rw [if_pos hh] at ret
        rw [knotStep,ret]

theorem bole_ids (f : BarkFrame n) : rindIds (boleReply f) ≤ 2*(n*(n+1))+2*n := by
  unfold boleReply
  split
  · let g := (f.heavy f.answers).1
    have le (xs : List (Fin n)) :
        (xs.map (fun i => (g i).val.size+1)).sum ≤ xs.length*(n+1) := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        have a : (g i).val.size ≤ (g i).val := Nat.size_le.mpr Nat.lt_two_pow_self
        have b := (g i).isLt
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        omega
    change rindIds (barkVec g) ≤ _
    simp only [rindIds,barkVec,List.map_map,Function.comp_def,List.length_map,List.length_finRange]
    have h := le (List.finRange n)
    rw [List.length_finRange] at h
    omega
  · simp [rindIds]

def boleInput (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ)) (v : List ℕ) :=
  2*rindInput r f + 2*rindWords ys + rindIds v + 2

theorem bole_input (G : SignedGraph (Fin n)) (hn : 2 ≤ n) (r i : ℕ) (f : BarkFrame n)
    (ctx : RindFrame r i f) :
    boleInput r f f.answers (boleReply f) ≤ 512*((binaryWork G r)^6)^2 := by
  have cap := (rind_input G hn r i f ctx).2
  have ids := bole_ids f
  have size := (sap_room G r hn).1
  have g : n^2 ≤ ((binaryWork G r)^6)^2 := by
    have pos : 0 < binaryWork G r := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at size
      simp at size
      omega
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left size 2).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right pos (by decide))
  have a : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [mul_add,mul_one,← pow_two] at ids
  unfold rindReply at cap
  unfold boleInput
  omega

def bolePrice (T : Polynomial ℕ) (r : ℕ) (x : BarkState n) :=
  match boleSlot x with
  | none => 0
  | some (f,ys,v) => T.eval (boleInput r f ys v)

theorem bole_price (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (hn : 2 ≤ n) (r i : ℕ) :
    bolePrice T r (rindAt G r i) ≤ T.eval 512 * (binaryWork G r)^(12*T.natDegree) := by
  unfold bolePrice
  cases hit : boleSlot (rindAt G r i) with
  | none => exact Nat.zero_le _
  | some row =>
    obtain ⟨f,ys,v⟩ := row
    obtain ⟨st,ctx,rfl,rfl,_⟩ := bole_slot r _ (rind_safe G (by omega) r i)
      (bole_saved G (by omega) r i) f ys v hit
    have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
    have le := pricing_scale T (bole_input G hn r st.length f ctx) (Nat.pow_pos pos)
    rw [← pow_mul,← Nat.mul_assoc] at le
    exact le

def boleCost (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((List.range (4*binaryWork G r)).map (fun i => bolePrice T r (rindAt G r i))).sum

theorem bole_work (T : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    boleCost T G r ≤ 4*T.eval 512 * (binaryWork G r)^(12*T.natDegree+1) := by
  let t := fun i => bolePrice T r (rindAt G r i)
  have sum (xs : List ℕ) :
      (xs.map t).sum ≤ xs.length * (T.eval 512 * (binaryWork G r)^(12*T.natDegree)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (bole_price T G hn r i)
  apply (sum (List.range (4*binaryWork G r))).trans
  rw [List.length_range,pow_succ]
  exact le_of_eq (by ring)

def boleFactor (P Q T : Polynomial ℕ) := 4*rindFactor P Q + 4*T.eval 512
def boleDegree (P Q T : Polynomial ℕ) := max (rindDegree P Q) (12*T.natDegree) + 2

theorem bole_rate (P Q T : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + (rindCost P Q G r + boleCost T G r) : ℕ) : ℝ) ≤
      (9 + (boleFactor P Q T : ℝ)) * ((n : ℝ)^(1600720/δ))^(boleDegree P Q T)) := by
  apply zBranch_shape G ε he q (fun j => rindCost P Q G j + boleCost T G j)
    (boleFactor P Q T) (boleDegree P Q T) (Nat.le_add_left _ _)
  intro j hn
  have pos : 0 < binaryWork G j := by unfold binaryWork seedFee; positivity
  rw [boleFactor,add_mul]
  have x : rindDegree P Q + 1 ≤ boleDegree P Q T :=
    Nat.add_le_add (le_max_left _ _) (by decide)
  have y : 12*T.natDegree + 1 ≤ boleDegree P Q T :=
    Nat.add_le_add (le_max_right _ _) (by decide)
  exact Nat.add_le_add
    ((rind_work P Q G j hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos x)))
    ((bole_work T G j hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos y)))

#print axioms bole_push
#print axioms bole_saved
#print axioms bole_slot
#print axioms bole_ids
#print axioms bole_input
#print axioms bole_price
#print axioms bole_work
#print axioms bole_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
