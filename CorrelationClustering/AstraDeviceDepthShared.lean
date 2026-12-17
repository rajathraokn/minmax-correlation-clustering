import CorrelationClustering.AstraDeviceShareSupply

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobBody (d : Four Tape) := protect d.2.2.1.reverse (protect d.2.2.2 [])

def scaledBody (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let l := (enumerate xs Q).toFinset.card
  let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
  let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
  if 1 < Q.card then jobBody (heavyInput src H B r l scale) else []

theorem recover_job (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :
    extendJob (unary n) (extendJob (scaleTape Z) (scaledBody read Q H B r Z)) =
      (scaledArg read Q H B r Z).1 := by
  have pair (x y z v : Tape) :
      extendJob x (extendJob y (protect z v)) =
        protect x.reverse (protect y.reverse (protect z v)) := by
    have cons (s t : Tape) : (protect s t).head?.isSome = true := by cases s <;> rfl
    simp only [extendJob,conditionalFrame,cons,if_true]
  unfold scaledBody scaledArg
  dsimp only
  split
  · unfold jobBody
    rw [pair]
    rfl
  · rfl

def bundle (g : Four Tape) (ps : List (GridPass n)) (Z : ℕ) (matrix body : Tape) :=
  onceTapes (unary n) (scaleTape Z) (protect g.1 []) (protect g.2.1 [])
    (protect g.2.2.1 (wordBits (n := n) none))
    (protect g.2.2.2 (protect (passRaw ps).reverse matrix)) body

theorem bundle_run (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (ps : List (GridPass n)) (U : Finset (Fin n)) (w : Tape) :
    let g := siblingFeed (siblingArgs read B r L L) ds (childBuffer U w)
    let start := bundle g ps Z (matrixInput read) (scaledBody read Q H B r Z)
    let target := sealTapes (siblingStart read B r L L ds ps U (scaleTape Z) w (matrixInput read))
      (scaledArg read Q H B r Z).1
    ∃ i ≤ 3*tapeSize ((),target), Stops shareSupply (.inl .start,start) (.inr (.inr .done),target) i := by
  intro g start target
  let a := protect g.1 []
  let b := protect g.2.1 []
  let c := protect g.2.2.1 (wordBits (n := n) none)
  let d := protect g.2.2.2 (protect (passRaw ps).reverse (matrixInput read))
  have h := share_supply (unary n) (scaleTape Z) a b c d (scaledBody read Q H B r Z)
  have f (x v : Tape) : protect x [] ++ v = protect x v := by simp [protect]
  have e : sealTapes (a++unary n,b++scaleTape Z,c,d) (scaledArg read Q H B r Z).1 = target := by
    unfold a b
    rw [f,f]
    rfl
  rw [recover_job,e] at h
  exact ⟨_,e ▸ supply_time (unary n) (scaleTape Z) a b c d (scaledArg read Q H B r Z).1,h⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 20000 in
def depthShared := seqTable shareSupply depthScaled
  (fun _ => .inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))))

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 9000000 in
/-- A single header supplies both the parent and any heavy job. -/
theorem depth_shared (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) (hk : countIn ≤ n+Z) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 1).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := (packedDistinct (sourceJobs xs U ps).1).1
    let f := fun P => retainExecute (List.nodup_finRange n) B k 1 P L L read
    let codes := (retainCache (List.nodup_finRange n) U ps f).1
    let b := blank (ps.map viewPass)
    let H := (heavyScan xs U codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let w := layerSuffix S U (sourceValue grid.1.1.val) z
    let g := siblingFeed (siblingArgs read B r L L) ds (childBuffer U w)
    let start := bundle g ps Z (matrixInput read) (scaledBody read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let T := 50*depthBound n k out.2 z.length+6*(z.length+passBudget n)+1
    ∃ i ≤ T, Stops depthShared (.inl (.inl .start),start)
      (.inr (.inr (.inr (.done (.inr (.inr (.inr .done)))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthShared j (.inl (.inl .start),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q w g start out T
  obtain ⟨i,hi,h,s⟩ := depth_scaled hn read S B r countIn Z z hk
  obtain ⟨j,hj,t⟩ := bundle_run read Q H B r Z L ds ps U w
  have run := seq_stops (q := depthScaled)
    (fun _ => .inl (.start (.inl (.inl (.inl (.start (.inl (.inr false)))))))) t h
  have size := (s 0 _ rfl).2
  have charge : j ≤ 3*(2*(z.length+passBudget n)+8*(2*depthBound n k out.2 z.length)) :=
    hj.trans (Nat.mul_le_mul_left 3 size)
  change i ≤ 2*depthBound n k out.2 z.length at hi
  have bound : j+1+i ≤ T := by unfold T; omega
  exact ⟨_,bound,run,sealed_space (xs.map out.1) z hn (by simp [xs]) bound run⟩

#print axioms recover_job
#print axioms bundle_run
#print axioms depth_shared
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
