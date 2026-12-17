import CorrelationClustering.AstraDeviceTwigMask

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def twigRound (m u : ℕ) (bs ts : Tape) (xs : List ℚ) :=
  let U := flagPoints bs
  let T := flagPoints ts
  let j := winningTick (rectScores bs.length m u 1 2 U T xs)
  let cs := rectOrder bs.length j u U T xs
  let f := fun y => localChoice bs.length y ((j : ℚ)/u) xs cs
  let tests := flagPoints (sweepFlags false ts j u xs cs)
  (sweepFlags true ts j u xs cs,tests.map fun c => (c,harvestClass bs f c))

theorem twig_round (read : Query (Fin n)) (U T : Finset (Fin n)) (m u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let p := sweepPass get U T m u 1 2
    twigRound m u (packedMask U) (packedMask T) (stretchRows (denseRows read)) =
      (packedMask (T \ p.2),twigTags U [viewPass p]) := by
  intro vs get p
  have len : (packedMask U).length = n := by simp [packedMask]
  simp only [twigRound,len,flag_points,rect_score,rect_tick,rect_order,sweep_flags,if_true,
    Bool.false_eq_true,if_false,p,get,vs]
  simp only [distancePoints,twigTags,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,viewPass]
  refine Prod.ext rfl (List.map_congr_left ?_)
  intro i _
  exact Prod.ext rfl (harvest_class U _ _ (harvest_choice read U T m u) i)

def twigRounds (k L : ℕ) (bs : Tape) (xs : List ℚ) :
    ℕ → Tape × List (ℕ × Tape) → Tape × List (ℕ × Tape)
  | 0, a => a
  | j+1, a =>
    let b := twigRound (2*k) L bs a.1 xs
    twigRounds k L bs xs j (b.1,a.2 ++ b.2)

theorem twig_cover (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ)
    (acc : List (ℕ × Tape)) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let ps := (sourceCover vs get U L k j T).1.1.1
    (twigRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,acc)).2 =
      acc ++ twigTags U (ps.map viewPass) := by
  intro vs get ps
  unfold ps
  induction j generalizing T acc with
  | zero => simp [twigRounds,sourceCover,twigTags]
  | succ j ih =>
    rw [twigRounds,twig_round,sourceCover]
    dsimp only
    rw [ih]
    simp only [twigTags,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,sweepPass,get,vs]

theorem twig_tags (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
    let tags := twigTags grid.1.2 (grid.2.map viewPass)
    let raw := (sourceJobs vs grid.1.2 grid.2).1
    tags.map Prod.snd = raw.map packedMask ∧ tags.length ≤ n ∧
      ∀ t ∈ tags, t.1 < n ∧ t.2.length = n := by
  intro vs get grid tags raw
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec (fun i => List.mem_finRange i) (List.nodup_finRange n)
    get S (count K Z).1 (scaleWord k Z).1.1 L k M
  have e : tags.map Prod.snd = raw.map packedMask := by
    unfold raw
    rw [eq]
    simp only [tags,twigTags,jobs,List.map_flatMap,List.map_map,Function.comp_def,grid,get,vs]
  refine ⟨e,?_,?_⟩
  · have l := congrArg List.length e
    simp only [List.length_map] at l
    exact l.le.trans ((congrArg List.length eq).le.trans (jl.trans List.length_finRange.le))
  · intro t ht
    obtain ⟨p,_,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact ⟨v.isLt,by simp [packedMask]⟩

def twigGrid (k K Z L M : ℕ) (bs : Tape) (xs : List ℚ) (rows : TwigData) :=
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  twigMask us (twigRounds k L us xs k (ts,[])).2 rows

theorem twig_grid (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := (packedDistinct (sourceJobs vs U ps).1).1
    let rows := twigRows ds (fun P => (retainView (f P)).1)
    let codes := (retainCache (List.nodup_finRange n) U ps f).1
    twigGrid k K Z L (min M n) (packedMask S) (stretchRows (denseRows read)) rows =
      packedMask (heavyScan vs U codes (blank (ps.map viewPass))).1 := by
  intro vs get m u grid U ps ds rows codes
  have h : 128*Z = u := by simp [u,scaleWord_eq]
  have len : (packedMask U).length = n := by simp [packedMask]
  have d : ds = requests vs U (ps.map viewPass) := by
    obtain ⟨eq,_,jl,_⟩ := retainJobs_spec (fun i => List.mem_finRange i) (List.nodup_finRange n)
      get S m u L k M
    have size : (sourceJobs vs U ps).1.length ≤ vs.length := (congrArg List.length eq).le.trans jl
    unfold ds
    rw [(packedDistinct_spec (fun i => List.mem_finRange i) _ size).1,(distinct_spec _).1,eq]
    rfl
  have e := sprout_clip (packedMask U) (256*(128*Z)) M (stretchRows (denseRows read))
  rw [len] at e
  have a : codes = Exec.codes U (fun P => (retainView (f P)).1) (ps.map viewPass) :=
    twig_cache get S m u L k M f
  unfold rows
  rw [d,a,← twig_mask,twigGrid,gate_grid read S k K Z L M,e,periphery_mask,h,twig_cover,List.nil_append]
  rfl

#print axioms twig_round
#print axioms twig_cover
#print axioms twig_tags
#print axioms twig_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
