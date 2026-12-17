import CorrelationClustering.AstraDeviceCrownRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def barkVec (g : Fin n → Fin n) := (List.finRange n).map fun i => (g i).val

def barkDecode (xs : List ℕ) (i : Fin n) : Fin n :=
  let v := xs[i.val]?.getD i.val
  if h : v < n then ⟨v,h⟩ else i

theorem bark_read (g : Fin n → Fin n) : barkDecode (barkVec g) = g := by
  funext i
  simp [barkDecode,barkVec,List.getElem?_map]

def barkChild (ds : List (Finset (Fin n))) (ys : List (List ℕ)) (P : Finset (Fin n)) :
    Result (Fin n) :=
  (barkDecode (twigRead (packedMask P) ((ds.map packedMask).zip ys)),0)

theorem bark_child (ds : List (Finset (Fin n))) (child : Finset (Fin n) → Result (Fin n))
    (P : Finset (Fin n)) (hp : P ∈ ds) :
    (barkChild ds (crownLabels ds child) P).1 = (child P).1 := by
  let rows := twigRows ds (fun Q => (child Q).1)
  have e : (ds.map packedMask).zip (crownLabels ds child) = rows := by
    simpa only [rows,twigRows,List.map_map,Function.comp_def,crownLabels] using bud_zip rows
  funext i
  simp only [barkChild,e,barkDecode,rows,twig_read P ds _ hp i]
  simp

theorem bark_jobs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let grid := (indexedGrid vs get S m u L k M).1.1.1
    let ds := layerSets vs get S m u L k M
    let tab := fun f => (runJobs vs grid.1.2 grid.2 f).1
    tab (barkChild ds (crownLabels ds child)) = tab child := by
  intro vs grid ds tab
  have eq : ds = requests vs grid.1.2 grid.2 := (distinct_spec _).1
  have len : (requests vs grid.1.2 grid.2).length ≤ n :=
    eq ▸ (show ds.length ≤ n from (crown_keys get S m u L k M).2.2)
  unfold tab
  rw [crown_cache _ _ _ len,crown_cache _ _ _ len]
  apply codes_ext (fun i => List.mem_finRange i)
  intro P hp
  exact bark_child ds child P (eq.symm ▸ hp)

theorem bark_branch (get : Fin n → Fin n → ℚ × ℕ) (h : Finset (Fin n) × Finset (Fin n))
    (next : Resume (Fin n)) (v : List ℕ)
    (hv : 1 < h.2.card → v = barkVec (next h.1 (enumerate (List.finRange n) h.2)
      (layerTree (List.finRange n) get h.2)).1) :
    let vs := List.finRange n
    (indexedBranch vs get h.1 h.2 (fun _ _ _ => (barkDecode v,0))).1.1.1 =
      (indexedBranch vs get h.1 h.2 next).1.1.1 := by
  intro vs
  unfold indexedBranch
  split
  · rename_i ht
    rw [hv ht,bark_read]
    rfl
  · rfl

set_option maxHeartbeats 1500000 in
theorem bark_join (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (fee : ℕ → ℕ → ℕ) (v : List ℕ) :
    let vs := List.finRange n
    let ds := layerSets vs get S m u L k M
    let f := barkChild ds (crownLabels ds child)
    let h := layerHeavy vs get S m u L k M child
    layerHeavy vs get S m u L k M f = h ∧
    ((1 < h.2.card → v = barkVec (next h.1 (enumerate vs h.2) (layerTree vs get h.2)).1) →
      (indexedLayer vs get S m u L k M f (fun _ _ _ => (barkDecode v,0)) (fun _ _ => 0)).1.1 =
      (indexedLayer vs get S m u L k M child next fee).1.1) := by
  intro vs ds f h
  have eq := bark_jobs get S m u L k M child
  dsimp only at eq
  constructor
  · dsimp only [layerHeavy,h,f,ds,vs]
    rw [eq]
  · intro hv
    have e := bark_branch get h next v hv
    dsimp only [h,layerHeavy,vs] at e
    dsimp only [indexedLayer,f,ds,vs]
    rw [eq,e]

structure BarkFrame (n : ℕ) where
  B : ℕ
  k : ℕ
  s : ℕ
  S : Finset (Fin n)
  K : ℕ
  Z : ℕ
  w : Query (Fin n)

namespace BarkFrame
variable (f : BarkFrame n)

def p := (scaleWord f.k f.Z).1
def get := (meterMatrix (List.finRange n) f.w).1
def m := (count f.K f.Z).1
def M := (thresholdWord f.B f.Z f.s).1
def ds := crownChildren f.w f.S f.k f.K f.Z f.p.2.1 f.M
def h (ys : List (List ℕ)) :=
  layerHeavy (List.finRange n) f.get f.S f.m f.p.1 f.p.2.1 f.k f.M (barkChild f.ds ys)
def finish (ys : List (List ℕ)) (v : List ℕ) :=
  barkVec (indexedLayer (List.finRange n) f.get f.S f.m f.p.1 f.p.2.1 f.k f.M
    (barkChild f.ds ys) (fun _ _ _ => (barkDecode v,0)) (fun _ _ => 0)).1.1
def size (ys : List (List ℕ)) := (enumerate (List.finRange n) (f.h ys).2).toFinset.card
def down (ys : List (List ℕ)) : Sap n :=
  let tree := layerTree (List.finRange n) f.get (f.h ys).2
  let w := (Mix.prepare (List.finRange n) f.w (fun i j => (f.get i j).1) tree (f.size ys)).1
  ⟨f.w,w,some ((f.h ys).1,f.p.1,f.size ys)⟩

/-- Specifications used only in the proof of the transition system. -/
def light (P : Finset (Fin n)) :=
  indexedExecute (List.finRange n) f.B f.k f.s P f.p.2.1 f.p.2.1 f.w
def answers := crownLabels f.ds f.light
def heavy (ys : List (List ℕ)) :=
  indexedExecute (List.finRange n) f.B f.k f.s (f.h ys).1 (f.size ys) f.p.2.2 (f.down ys).dst
def result := indexedExecute (List.finRange n) f.B f.k (f.s+1) f.S f.K f.Z f.w
end BarkFrame

theorem bark_frame (f : BarkFrame n) :
    f.h f.answers = layerHeavy (List.finRange n) f.get f.S f.m f.p.1 f.p.2.1 f.k f.M f.light := by
  exact (bark_join f.get f.S f.m f.p.1 f.p.2.1 f.k f.M f.light
    (fun _ _ _ => (id,0)) (fun _ _ => 0) []).1

set_option maxHeartbeats 1500000 in
theorem bark_return (f : BarkFrame n) (v : List ℕ)
    (hv : 1 < (f.h f.answers).2.card → v = barkVec (f.heavy f.answers).1) :
    f.finish f.answers v = barkVec f.result.1 := by
  let vs := List.finRange n
  let next : Resume (Fin n) := fun A qs tree =>
    let l := qs.toFinset.card
    let a := Mix.prepare vs f.w (fun i j => (f.get i j).1) tree l
    payList (indexedExecute vs f.B f.k f.s A l f.p.2.2 a.1) a.2
  let fee := fun g c => 1+vs.length*vs.length+f.m+f.k*(2*f.k)+g+
    (thresholdWord f.B f.Z f.s).2+(scaleWord f.k f.Z).2+c+
    reserve vs.length g (measuredRoom vs f.get f.m f.k f.Z).1+(meterMatrix vs f.w).2
  unfold BarkFrame.finish BarkFrame.result
  rw [indexedExecute]
  apply congrArg barkVec
  refine (bark_join f.get f.S f.m f.p.1 f.p.2.1 f.k f.M f.light next
    fee v).2 ?_
  unfold BarkFrame.heavy BarkFrame.down BarkFrame.size at hv
  rw [bark_frame] at hv
  exact hv

def barkForest (f : BarkFrame n) (ds : List (Finset (Fin n))) :=
  (ds.map fun P => arborTree f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w)).flatten

def barkTail (f : BarkFrame n) (ys : List (List ℕ)) :=
  if 1 < (f.h ys).2.card then
    arborTree f.B f.k f.s (f.h ys).1 (f.size ys) f.p.2.2 (f.down ys) else []

theorem bark_tree (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :
    let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
    arborTree B k (s+1) S K Z a =
      some a.via :: ((barkForest f f.ds ++ barkTail f f.answers) ++ [none]) := by
  intro f
  unfold barkTail BarkFrame.down BarkFrame.size
  rw [bark_frame,arborTree]
  rfl

inductive BarkCont (n : ℕ) where
  | light (f : BarkFrame n) (todo : List (Finset (Fin n))) (ys : List (List ℕ))
  | heavy (f : BarkFrame n) (ys : List (List ℕ))

inductive BarkState (n : ℕ) where
  | call (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) (st : List (BarkCont n))
  | feed (f : BarkFrame n) (todo : List (Finset (Fin n))) (ys : List (List ℕ))
      (st : List (BarkCont n))
  | done (v : List ℕ) (st : List (BarkCont n))
  | halt (v : List ℕ)

def barkPop (v : List ℕ) : List (BarkCont n) → BarkState n
  | [] => .halt v
  | .light f ds ys :: st => .feed f ds (ys ++ [v]) st
  | .heavy f ys :: st => .done (f.finish ys v) st

/-- Only the parent and accumulated replies are available when scheduling a heavy child. -/
def barkStep : BarkState n → BarkState n × List (ArborOp n)
  | .call _ _ 0 _ _ _ a st => (.done (barkVec (n := n) id) st,[some a.via])
  | .call B k (s+1) S K Z a st =>
    let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
    (.feed f f.ds [] st,[some a.via])
  | .feed f (P::ps) ys st =>
    (.call f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w) (.light f ps ys :: st),[])
  | .feed f [] ys st =>
    if 1 < (f.h ys).2.card then
      (.call f.B f.k f.s (f.h ys).1 (f.size ys) f.p.2.2 (f.down ys) (.heavy f ys :: st),[])
    else (.done (f.finish ys []) st,[])
  | .done v st => (barkPop v st,[none])
  | .halt v => (.halt v,[])

def barkTick (x : BarkState n × List (ArborOp n)) :=
  let a := barkStep x.1
  (a.1,x.2 ++ a.2)

def BarkPath (x y : BarkState n) (es : List (ArborOp n)) (t : ℕ) :=
  ∀ out, barkTick^[t] (x,out) = (y,out ++ es)

theorem bark_step {x y : BarkState n} {es : List (ArborOp n)} (h : barkStep x = (y,es)) :
    BarkPath x y es 1 := by
  intro out
  change ((barkStep x).1,out ++ (barkStep x).2) = _
  rw [h]

theorem bark_append {x y z : BarkState n} {es ps : List (ArborOp n)} {t u : ℕ}
    (a : BarkPath x y es t) (b : BarkPath y z ps u) :
    BarkPath x z (es ++ ps) (t+u) := by
  intro out
  rw [Nat.add_comm,Function.iterate_add_apply,a out,b,List.append_assoc]

def BarkCorrect (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :=
  ∀ st, ∃ t, t+1 ≤ 2*(arborTree B k s S K Z a).length ∧
    BarkPath (.call B k s S K Z a st)
      (barkPop (barkVec (indexedExecute (List.finRange n) B k s S K Z a.dst).1) st)
      (arborTree B k s S K Z a) t

theorem bark_forest (f : BarkFrame n) (ds : List (Finset (Fin n))) (st : List (BarkCont n))
    (ih : ∀ P, BarkCorrect f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w)) (ys : List (List ℕ)) :
    ∃ t, t ≤ 2*(barkForest f ds).length ∧
      BarkPath (.feed f ds ys st) (.feed f [] (ys ++ crownLabels ds f.light) st)
        (barkForest f ds) t := by
  induction ds generalizing ys with
  | nil =>
    refine ⟨0,Nat.zero_le _,?_⟩
    intro out
    simp [barkForest,crownLabels]
  | cons P ps rec =>
    let v := barkVec (f.light P).1
    let stack := BarkCont.light f ps ys :: st
    obtain ⟨t,ht,child⟩ := ih P stack
    obtain ⟨u,hu,rest⟩ := rec (ys ++ [v])
    have push : BarkPath (.feed f (P::ps) ys st)
        (.call f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w) stack) [] 1 := bark_step rfl
    have link : BarkPath (.feed f (P::ps) ys st) (.feed f ps (ys ++ [v]) st)
        (arborTree f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w)) (1+t) :=
      bark_append push child
    refine ⟨1+t+u,?_,?_⟩
    · simp only [barkForest,List.map_cons,List.flatten_cons,List.length_append] at hu ⊢
      omega
    · rw [List.append_assoc,List.singleton_append] at rest
      exact bark_append link rest

theorem bark_tail (f : BarkFrame n) (st : List (BarkCont n))
    (ih : ∀ S K Z (a : Sap n), BarkCorrect f.B f.k f.s S K Z a) :
    ∃ t, t ≤ 1 + 2*(barkTail f f.answers).length ∧
      BarkPath (.feed f [] f.answers st) (.done (barkVec f.result.1) st)
        (barkTail f f.answers) t := by
  unfold barkTail
  by_cases hh : 1 < (f.h f.answers).2.card
  · rw [if_pos hh]
    let stack := BarkCont.heavy f f.answers :: st
    have push : BarkPath (.feed f [] f.answers st)
        (.call f.B f.k f.s (f.h f.answers).1 (f.size f.answers) f.p.2.2 (f.down f.answers) stack)
        [] 1 := bark_step (by rw [barkStep,if_pos hh])
    obtain ⟨t,ht,child⟩ := ih (f.h f.answers).1 (f.size f.answers) f.p.2.2 (f.down f.answers) stack
    refine ⟨1+t,by omega,?_⟩
    rw [← bark_return f (barkVec (f.heavy f.answers).1) (fun _ => rfl)]
    exact bark_append push child
  · rw [if_neg hh]
    refine ⟨1,by simp,bark_step ?_⟩
    rw [barkStep,if_neg hh,bark_return f [] (fun h => (hh h).elim)]

set_option maxHeartbeats 1500000 in
theorem bark_correct (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :
    BarkCorrect B k s S K Z a := by
  induction s generalizing S K Z a with
  | zero =>
    intro st
    refine ⟨2,by rw [arborTree]; simp,?_⟩
    rw [indexedExecute,arborTree]
    intro out
    simp [Function.iterate_succ_apply,barkTick,barkStep]
  | succ s ih =>
    intro st
    let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
    have enter : BarkPath (.call B k (s+1) S K Z a st) (.feed f f.ds [] st)
        [some a.via] 1 := bark_step rfl
    obtain ⟨i,hi,lights⟩ := bark_forest f f.ds st (fun P => ih P _ _ _) []
    obtain ⟨j,hj,heavy⟩ := bark_tail f st ih
    have leave : BarkPath (.done (barkVec f.result.1) st)
        (barkPop (barkVec f.result.1) st) [none] 1 := bark_step rfl
    rw [bark_tree]
    refine ⟨1+(i+j+1),?_,?_⟩
    · change _ ≤ 2*(some a.via :: ((barkForest f f.ds ++ barkTail f f.answers) ++ [none])).length
      simp only [List.length_cons,List.length_append,List.length_nil]
      omega
    · exact bark_append enter (bark_append (bark_append lights heavy) leave)

def barkStart [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :
    BarkState n :=
  match (searchDB db r h n le_rfl).1 with
  | none => .halt (barkVec (n := n) id)
  | some a =>
    if n = 0 then .halt (barkVec (n := n) id)
    else if a.B = 0 then .halt (barkVec (Mix.zero (List.finRange n) a.read).1)
    else .call a.B (startWord n r).1.1 r (rootSet n) 1 (startWord n r).1.2 (sapSame a.read) []

theorem bark_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :
    ∃ t ≤ 2*(arborDispatch db r h).2.length,
      BarkPath (barkStart db r h) (.halt (barkVec (indexedDispatch db r h).1))
        (arborDispatch db r h).2 t := by
  have stop (v : List ℕ) : ∃ t ≤ 2*([] : List (ArborOp n)).length,
      BarkPath (.halt v : BarkState n) (.halt v) [] t :=
    ⟨0,le_rfl,fun out => by simp⟩
  dsimp only [barkStart,indexedDispatch,arborDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact stop _
  | some a =>
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact stop _
    by_cases hz : a.B = 0
    · simp only [if_neg hn,if_pos hz]
      exact stop _
    simp only [if_neg hn,if_neg hz,indexedFinish,List.length_finRange]
    obtain ⟨t,le,ok⟩ := bark_correct a.B (startWord n r).1.1 r (rootSet n) 1
      (startWord n r).1.2 (sapSame a.read) []
    exact ⟨t,(Nat.le_succ t).trans le,ok⟩

def barkInitial (G : SignedGraph (Fin n)) (r : ℕ) :=
  @barkStart n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem bark_run (G : SignedGraph (Fin n)) (r : ℕ) :
    ∃ t ≤ 4*binaryWork G r, barkTick^[t] (barkInitial G r,[]) =
      (.halt (barkVec (indexedRun G r).1),(arborRun G r).2) := by
  obtain ⟨t,le,ok⟩ := @bark_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  change t ≤ 2*(arborRun G r).2.length at le
  rw [arbor_size (arbor_run G r).1] at le
  have h := (sap_run G r).1
  exact ⟨t,by omega,ok []⟩

def barkFuel (n r : ℕ) := 4*(n+524288)^(4445*r+22238)

theorem bark_fuel (G : SignedGraph (Fin n)) (r : ℕ) :
    barkTick^[barkFuel n r] (barkInitial G r,[]) =
      (.halt (barkVec (indexedRun G r).1),(arborRun G r).2) := by
  obtain ⟨t,le,ok⟩ := bark_run G r
  have bound : t ≤ barkFuel n r := le.trans (Nat.mul_le_mul_left 4 (binaryWork_le G r))
  rw [← Nat.sub_add_cancel bound,Function.iterate_add_apply,ok]
  apply Function.iterate_fixed
  simp [barkTick,barkStep]

#print axioms bark_read
#print axioms bark_child
#print axioms bark_jobs
#print axioms bark_branch
#print axioms bark_join
#print axioms bark_frame
#print axioms bark_return
#print axioms bark_tree
#print axioms bark_step
#print axioms bark_append
#print axioms bark_forest
#print axioms bark_tail
#print axioms bark_correct
#print axioms bark_dispatch
#print axioms bark_run
#print axioms bark_fuel
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
