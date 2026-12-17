import CorrelationClustering.AstraDeviceBarkRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem rind_scale (G : SignedGraph (Fin n)) (hn : 2 ≤ n) {i r Z : ℕ}
    (hi : i ≤ r) (hz : ScaleAt n r i Z) : Z ≤ (binaryWork G r)^11 := by
  have a : 524288*n^2 ≤ (n^2+1)^11 := by
    have l : 524288 ≤ n^20 :=
      (show 524288 ≤ (2:ℕ)^20 by decide).trans (Nat.pow_le_pow_left hn 20)
    calc
      _ ≤ n^20*n^2 := Nat.mul_le_mul_right _ l
      _ = (n^2)^11 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have b : (2*n)^2 ≤ (n^4)^11 := by
    have h : 2*n ≤ n^2 := by nlinarith
    apply (Nat.pow_le_pow_left h 2).trans
    rw [← pow_mul]
    exact Nat.le_self_pow (by decide : 11 ≠ 0) _
  have c : Exec.cellCap n r ≤ binaryWork G r := by
    apply le_trans _ (canopy_seed G r)
    generalize Exec.cellCap n r = t
    nlinarith [Nat.zero_le (t^3)]
  apply (scale_bound (by omega) hz).trans
  apply le_trans _ (Nat.pow_le_pow_left c 11)
  rw [Exec.cellCap,mul_pow ((n^2+1)^r),← pow_mul (n^2+1),mul_comm r, pow_mul (n^2+1)]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left a i).trans
    (Nat.pow_le_pow_right (by positivity) hi)) b

def RindCtx (r i B k s K Z : ℕ) (w : Query (Fin n)) :=
  B ≤ n ∧ k = rounds n ∧ i+s = r ∧ K ≤ n+Z ∧
  ScaleAt n r i Z ∧ Canopy r (sapBits n r i) w

def RindFrame (r i : ℕ) (f : BarkFrame n) :=
  RindCtx r i f.B f.k (f.s+1) f.K f.Z f.w

/-- Each continuation names the vector owed by its active child. -/
def RindStack (r : ℕ) : List (BarkCont n) → List ℕ → Prop
  | [], _ => True
  | .light f ps ys :: st, v =>
    RindFrame r st.length f ∧ ys ++ v :: crownLabels ps f.light = f.answers ∧
      RindStack r st (barkVec f.result.1)
  | .heavy f ys :: st, v =>
    ys = f.answers ∧ 1 < (f.h f.answers).2.card ∧ v = barkVec (f.heavy f.answers).1 ∧
      RindStack r st (barkVec f.result.1)

def RindSafe (r : ℕ) : BarkState n → Prop
  | .call B k s S K Z a st =>
    RindCtx r st.length B k s K Z a.dst ∧ SapOK r a ∧
      RindStack r st (barkVec (indexedExecute (List.finRange n) B k s S K Z a.dst).1)
  | .feed f ps ys st =>
    RindFrame r st.length f ∧ ys ++ crownLabels ps f.light = f.answers ∧
      RindStack r st (barkVec f.result.1)
  | .done v st => RindStack r st v
  | .halt _ => True

theorem rind_pop (r : ℕ) (v : List ℕ) (st : List (BarkCont n)) (h : RindStack r st v) :
    RindSafe r (barkPop v st) := by
  cases st with
  | nil => trivial
  | cons c st =>
    cases c with
    | light f ps ys =>
      obtain ⟨ctx,eq,rest⟩ := h
      rw [barkPop,RindSafe,List.append_assoc,List.singleton_append]
      exact ⟨ctx,eq,rest⟩
    | heavy f ys =>
      obtain ⟨rfl,hh,rfl,rest⟩ := h
      rw [barkPop,RindSafe,bark_return f _ (fun _ => rfl)]
      exact rest

theorem rind_wide (r i : ℕ) (f : BarkFrame n) (h : RindFrame r i f) :
    Canopy r (canopyBits n r) f.w := by
  obtain ⟨_,_,hi,_,_,hw⟩ := h
  have pos : 0 < canopyStep n := by unfold canopyStep; positivity
  exact canopy_mono hw (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega : i ≤ r)))

theorem rind_light (r : ℕ) (f : BarkFrame n) (P : Finset (Fin n))
    (ps : List (Finset (Fin n))) (ys : List (List ℕ)) (st : List (BarkCont n))
    (h : RindSafe r (.feed f (P::ps) ys st)) :
    RindSafe r (barkStep (.feed f (P::ps) ys st)).1 := by
  rw [barkStep,RindSafe]
  obtain ⟨ctx,eq,rest⟩ := h
  refine ⟨?_,sap_hold _ _ (rind_wide _ _ f ctx),?_⟩
  · obtain ⟨b,k,d,_,z,w⟩ := ctx
    rw [List.length_cons]
    refine ⟨b,k,by omega,Nat.le_add_left _ _,?_,?_⟩
    · rw [BarkFrame.p,k,scaleWord_eq]
      exact .left z
    · have pos : 0 < canopyStep n := by unfold canopyStep; positivity
      exact canopy_mono w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.le_succ _)))
  · rw [RindStack]
    exact ⟨ctx,eq,rest⟩

theorem rind_heavy (hn : 0 < n) (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ))
    (st : List (BarkCont n)) (h : RindSafe r (.feed f [] ys st)) :
    RindSafe r (barkStep (.feed f [] ys st)).1 := by
  obtain ⟨ctx,eq,rest⟩ := h
  simp only [crownLabels,List.map_nil,List.append_nil] at eq
  subst ys
  rw [barkStep]
  by_cases hh : 1 < (f.h f.answers).2.card
  · rw [if_pos hh,RindSafe]
    have wide := rind_wide _ _ f ctx
    obtain ⟨b,k,d,_,z,w⟩ := ctx
    have hl : f.size f.answers ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hw : Canopy r (sapBits n r (st.length+1)) (f.down f.answers).dst :=
      sap_step r _ f.w w _ _ hl
    have hu : f.p.1.size ≤ sapWidth n r := by
      rw [BarkFrame.p,k,scaleWord_eq]
      exact sap_width hn z (by omega)
    rw [List.length_cons]
    refine ⟨⟨b,k,by omega,hl.trans (Nat.le_add_right _ _),?_,hw⟩,?_,?_⟩
    · rw [BarkFrame.p,k,scaleWord_eq]
      exact .right z
    · have pos : 0 < canopyStep n := by unfold canopyStep; positivity
      exact sap_mix r f.w wide (f.h f.answers).1 f.p.1 _ hu hl
        (canopy_mono hw (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))))
    · rw [RindStack]
      exact ⟨rfl,hh,rfl,rest⟩
  · rw [if_neg hh,RindSafe,bark_return f [] (fun h => (hh h).elim)]
    exact rest

theorem rind_step (hn : 0 < n) (r : ℕ) (x : BarkState n) (h : RindSafe r x) :
    RindSafe r (barkStep x).1 := by
  cases x with
  | halt v => trivial
  | done v st => exact rind_pop r v st h
  | feed f ps ys st =>
    cases ps with
    | nil => exact rind_heavy hn r f ys st h
    | cons P ps => exact rind_light r f P ps ys st h
  | call B k s S K Z a st =>
    obtain ⟨ctx,_,rest⟩ := h
    cases s with
    | zero => exact rest
    | succ s => exact ⟨ctx,rfl,rest⟩

theorem rind_start [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :
    RindSafe r (barkStart db r h) := by
  unfold barkStart
  cases hit : (searchDB db r h n le_rfl).1 with
  | none => trivial
  | some a =>
    by_cases hn : n = 0
    · simp [hn,RindSafe]
    by_cases hz : a.B = 0
    · simp [hz,hn,RindSafe]
    simp only [hn,hz,if_false,RindSafe,(startWord_spec n r).1]
    obtain ⟨b,hw⟩ := canopy_search db r h n le_rfl a hit
    have pos : 0 < canopyStep n := by unfold canopyStep; positivity
    refine ⟨⟨b,rfl,by simp,by omega,.start,?_⟩,sap_hold _ _
      (canopy_mono hw (Nat.le_mul_of_pos_left _ (by positivity))),?_⟩
    · simpa only [sapSame,sapBits,List.length_nil,pow_zero,one_mul] using hw
    · trivial

def rindAt (G : SignedGraph (Fin n)) (r i : ℕ) :=
  (barkTick^[i] (barkInitial G r,[])).1

theorem rind_safe (G : SignedGraph (Fin n)) (hn : 0 < n) (r i : ℕ) :
    RindSafe r (rindAt G r i) := by
  induction i with
  | zero => exact @rind_start n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  | succ i ih =>
    rw [rindAt,Function.iterate_succ_apply']
    exact rind_step hn r _ ih

def rindIds (xs : List ℕ) := 2*(xs.map (fun v => v.size+1)).sum + 2*xs.length

def rindWords (ys : List (List ℕ)) := 2*(ys.map rindIds).sum + 2*ys.length

theorem rind_words (f : BarkFrame n) :
    rindWords f.answers ≤ 4*n^3+8*n^2+2*n := by
  have one (g : Fin n → Fin n) : rindIds (barkVec g) ≤ 2*(n*(n+1))+2*n := by
    have le (xs : List (Fin n)) :
        (xs.map (fun i => (g i).val.size+1)).sum ≤ xs.length*(n+1) := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        have a : (g i).val.size ≤ (g i).val := Nat.size_le.mpr Nat.lt_two_pow_self
        have b := (g i).isLt
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        omega
    simp only [rindIds,barkVec,List.map_map,Function.comp_def,List.length_map,List.length_finRange]
    have h := le (List.finRange n)
    rw [List.length_finRange] at h
    omega
  have many (ds : List (Finset (Fin n))) :
      ((crownLabels ds f.light).map rindIds).sum ≤ ds.length*(2*(n*(n+1))+2*n) := by
    induction ds with
    | nil => simp [crownLabels]
    | cons P ds ih =>
      have h := one (f.light P).1
      change rindIds (barkVec (f.light P).1) + ((crownLabels ds f.light).map rindIds).sum ≤ _
      rw [List.length_cons,Nat.succ_mul]
      omega
  have bound : f.ds.length ≤ n := (crown_keys f.get f.S f.m f.p.1 f.p.2.1 f.k f.M).2.2
  have le := (many f.ds).trans (Nat.mul_le_mul_right _ bound)
  have size : f.answers.length ≤ n := by simpa [BarkFrame.answers,crownLabels] using bound
  unfold rindWords
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 le) (Nat.mul_le_mul_left 2 size)).trans
  exact le_of_eq (by ring)

def rindInput (r : ℕ) (f : BarkFrame n) :=
  4*f.B.size + 4*f.s + 4*f.K.size + 4*f.Z + 8*n + sapWire r f.w + 7

def rindReply (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ)) :=
  2*rindInput r f + 2 + 4*r + rindWords ys

set_option maxHeartbeats 900000 in
theorem rind_input (G : SignedGraph (Fin n)) (hn : 2 ≤ n) (r i : ℕ) (f : BarkFrame n)
    (ctx : RindFrame r i f) :
    rindInput r f ≤ 128*((binaryWork G r)^6)^2 ∧
    rindReply r f f.answers ≤ 128*((binaryWork G r)^6)^2 := by
  have wire := sap_wire G r hn f.w (rind_wide r i f ctx)
  obtain ⟨hb,_,hi,hk,hz,_⟩ := ctx
  have scale := rind_scale G hn (by omega : i ≤ r) hz
  obtain ⟨size,depth,_⟩ := sap_room G r hn
  let W := binaryWork G r
  have pos : 0 < W := by
    by_contra! h
    have e : binaryWork G r = 0 := Nat.eq_zero_of_le_zero h
    rw [e] at size
    simp at size
    omega
  have g : W^2 ≤ (W^6)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right pos (by decide)
  have z : W^11 ≤ (W^6)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right pos (by decide)
  have v : n^3 ≤ (W^6)^2 := by
    apply (Nat.pow_le_pow_left size 3).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  have words := rind_words f
  have sq : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : f.B.size ≤ f.B := Nat.size_le.mpr Nat.lt_two_pow_self
  have k : f.K.size ≤ f.K := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold W at g z v
  unfold rindReply rindInput
  constructor <;> omega

def rindPrice (P Q : Polynomial ℕ) (r : ℕ) : BarkState n → ℕ
  | .call B k (s+1) S K Z a _ => P.eval (rindInput r (⟨B,k,s,S,K,Z,a.dst⟩ : BarkFrame n))
  | .feed f [] ys _ => Q.eval (rindReply r f ys)
  | _ => 0

def rindFactor (P Q : Polynomial ℕ) := P.eval 128 + Q.eval 128
def rindDegree (P Q : Polynomial ℕ) := 12 * max P.natDegree Q.natDegree

theorem rind_price (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (hn : 2 ≤ n) (r : ℕ)
    (x : BarkState n) (h : RindSafe r x) :
    rindPrice P Q r x ≤ rindFactor P Q * (binaryWork G r)^rindDegree P Q := by
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  have cap (T : Polynomial ℕ) (e : T.eval 128 ≤ rindFactor P Q)
      (d : T.natDegree ≤ max P.natDegree Q.natDegree) {m : ℕ}
      (hm : m ≤ 128*((binaryWork G r)^6)^2) :
      T.eval m ≤ rindFactor P Q * (binaryWork G r)^rindDegree P Q := by
    apply (pricing_scale T hm (Nat.pow_pos pos)).trans
    rw [← pow_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul e (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left 12 d))
  cases x with
  | call B k s S K Z a st =>
    cases s with
    | zero => exact Nat.zero_le _
    | succ s =>
      exact cap P (Nat.le_add_right _ _) (le_max_left _ _)
        (rind_input G hn r st.length ⟨B,k,s,S,K,Z,a.dst⟩ h.1).1
  | feed f ps ys st =>
    cases ps with
    | cons _ _ => exact Nat.zero_le _
    | nil =>
      obtain ⟨ctx,eq,_⟩ := h
      simp only [crownLabels,List.map_nil,List.append_nil] at eq
      subst ys
      exact cap Q (Nat.le_add_left _ _) (le_max_right _ _) (rind_input G hn r st.length f ctx).2
  | _ => exact Nat.zero_le _

def rindCost (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((List.range (4*binaryWork G r)).map (fun i => rindPrice P Q r (rindAt G r i))).sum

theorem rind_work (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    rindCost P Q G r ≤ 4*rindFactor P Q * (binaryWork G r)^(rindDegree P Q+1) := by
  let t := fun i => rindPrice P Q r (rindAt G r i)
  have sum (xs : List ℕ) :
      (xs.map t).sum ≤ xs.length * (rindFactor P Q * (binaryWork G r)^rindDegree P Q) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (rind_price P Q G hn r _ (rind_safe G (by omega) r i))
  apply (sum (List.range (4*binaryWork G r))).trans
  rw [List.length_range,pow_succ]
  exact le_of_eq (by ring)

theorem rind_rate (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + rindCost P Q G r : ℕ) : ℝ) ≤
      (9 + (4*rindFactor P Q : ℕ)) * ((n : ℝ)^(1600720/δ))^(rindDegree P Q+2)) := by
  apply zBranch_shape G ε he q (rindCost P Q G) (4*rindFactor P Q) (rindDegree P Q+2)
    (Nat.le_add_left _ _)
  intro j hn
  have pos : 0 < binaryWork G j := by unfold binaryWork seedFee; positivity
  exact (rind_work P Q G j hn).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_succ _)))

#print axioms rind_scale
#print axioms rind_pop
#print axioms rind_wide
#print axioms rind_light
#print axioms rind_heavy
#print axioms rind_step
#print axioms rind_start
#print axioms rind_safe
#print axioms rind_words
#print axioms rind_input
#print axioms rind_price
#print axioms rind_work
#print axioms rind_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
