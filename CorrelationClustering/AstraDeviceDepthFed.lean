import CorrelationClustering.AstraDeviceLightBundle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem scale_budget (read : Query (Fin n)) (S : Finset (Fin n)) (B k countIn Z s : ℕ)
    (hk : countIn ≤ n+Z) :
    let E := (Mix.execute (List.finRange n) B k 2 S countIn Z read).2
    n+k*Z+1 ≤ depthBound n k E s := by
  intro E
  let m := (count countIn Z).1
  let H := radixSize read m k Z
  have a : max (16*((List.finRange n).length+1)) (16*(m+1)) ≤ H := le_max_left _ _
  rw [List.length_finRange] at a
  have b : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have e := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  have h : H ≤ E := by
    unfold E
    rw [← e]
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) H).trans (radix_charge read B k countIn Z 1 S)
  have le : k*Z ≤ H := (Nat.mul_le_mul (by omega : k ≤ 524288*(k+1)) (Nat.le_succ Z)).trans b
  have grow : E ≤ (524288*(k+1))^6*E := Nat.le_mul_of_pos_left E (by positivity)
  dsimp only [depthBound]
  omega

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24000 in
def depthFed := seqTable makeLightFeed depthShared (fun _ => .inl (.inl .start))

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 9000000 in
/-- Compute both scale transformations and all per-child scale fields from one parent header. -/
theorem depth_fed (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let start := lightBundle read B r Z L ds ps U w (scaledBody read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let T := 4050*depthBound n k out.2 z.length+356*(z.length+passBudget n)+58
    ∃ i ≤ T, Stops depthFed (.inl (.inl (.inl (.inl (.inl false)))),start)
      (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthFed j (.inl (.inl (.inl (.inl (.inl false)))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q w start out T
  obtain ⟨i,hi,h,s⟩ := depth_shared hn read S B r countIn Z z hk
  obtain ⟨j,hj,t⟩ := light_bundle hn read B r Z ds ps U w (scaledBody read Q H B r Z)
  have run := seq_stops (q := depthShared) (fun _ => .inl (.inl .start)) t h
  let D := depthBound n k out.2 z.length
  let F := 50*D+6*(z.length+passBudget n)+1
  have old := (s 0 _ rfl).2
  have size : n+rounds n*Z+1 ≤ D := by
    have e : rounds n = k := congrArg Prod.fst (startWord_spec n r).1.symm
    rw [e]
    exact scale_budget read S B k countIn Z z.length hk
  have charge : j ≤ 1200*D+7*(2*(z.length+passBudget n)+8*F) :=
    hj.trans (Nat.add_le_add (Nat.mul_le_mul_left 1200 size) (Nat.mul_le_mul_left 7 old))
  change i ≤ F at hi
  have bound : j+1+i ≤ T := by
    change j+1+i ≤ 4050*D+356*(z.length+passBudget n)+58
    unfold F at hi charge
    omega
  exact ⟨_,bound,run,sealed_space (xs.map out.1) z hn (by simp [xs]) bound run⟩

#print axioms scale_budget
#print axioms depth_fed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
