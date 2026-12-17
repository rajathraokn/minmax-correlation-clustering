import CorrelationClustering.AstraDeviceNodeUnfold

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem node_header (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z : ℕ) (t v : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let row := (gridQueries get S m u k).map Prod.fst
    let target := unfoldInput cs row (scoreJobs get S m u k) Z t [] v
    (headerResult k K Z (packedMask S) (stretchRows (denseRows read))).length ≤ target.2.1.length := by
  intro get m u cs row target
  let x := densePoint read
  let fee := fun c => (read c).2
  have g := (feed_start 0 x fee S k K Z t [] v).2
  have eq : meterMatrix (List.finRange n) (slotQuery 0 x fee) =
      meterMatrix (List.finRange n) read := dense_meter read
  have a := (gather_grid 0 x fee S m u k).1
  simp only [flag_start 0 x fee,eq] at g
  simp only [eq] at a
  rw [← dense_rows]
  rw [a] at g
  exact g

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_feed (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (k K Z B D : ℕ) (hk : K ≤ n+Z) (t v : Tape) (y : List (Fin n)) (len : y.length = n)
    (pos : 1 ≤ D) (size : 2*passBudget n ≤ D) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let qs := gridQueries get S m u k
    let E := (Mix.execute (List.finRange n) B k 2 S K Z read).2
    let a := sealTapes ([],[],[],writtenIds y []) []
    let w := controllerWord k K Z (packedMask S) (stretchRows (denseRows read))
    E ≤ D →
    (∃ i ≤ 133651*D + passBudget n + 11*E,
      ∃ r, Stops depthReply (.inl .next,replyInput cs qs Z t [] v) (r,a) i) →
    ∃ j ≤ 5483390*D, ∃ r, Stops depthFeed (.inl .start,[false,false,false],t,w,false::v) (r,a) j := by
  intro get m u cs qs E a w charge h
  obtain ⟨i,hi,c,run⟩ := node_unfold hn read S k K Z B D hk t v y h
  have g := dense_start read S k K Z t [] v
  simp only [feedInput,List.append_nil] at g
  have link := seq_stops (q := depthUnfold) (fun _ => .inl .next) g run
  let start := unfoldInput cs (qs.map Prod.fst) (scoreJobs get S m u k) Z t [] v
  have init : start.1.length + start.2.1.length + start.2.2.1.length + start.2.2.2.length ≤
      2*(0+passBudget n)+8*(133651*D+2*passBudget n+89*E) :=
    (sealed_space y [] hn len hi run 0 _ rfl).2
  have bill : (headerResult k K Z (packedMask S) (stretchRows (denseRows read))).length ≤
      start.2.1.length := node_header read S k K Z t v
  have cap := feed_rate _ i D E (passBudget n) _ (bill.trans (by omega)) hi rfl size charge pos
  exact ⟨_,cap,_,link⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_exit (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (k K Z B D : ℕ) (hk : K ≤ n+Z) (t v : Tape) (y : List (Fin n)) (len : y.length = n)
    (pos : 1 ≤ D) (size : 2*passBudget n ≤ D) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let qs := gridQueries get S m u k
    let E := (Mix.execute (List.finRange n) B k 2 S K Z read).2
    let a := sealTapes ([],[],[],writtenIds y []) []
    let w := controllerWord k K Z (packedMask S) (stretchRows (denseRows read))
    E ≤ D →
    (∃ i ≤ 133651*D + passBudget n + 11*E,
      ∃ r, Stops depthReply (.inl .next,replyInput cs qs Z t [] v) (r,a) i) →
    bundleCap t v (denseCap k K Z (packedMask S).length (denseRows read)) ≤ 87734246*D ∧
    BundleExit depthBundle (.inl (.inl .first)) (bundleWord t v w) (protect (writtenIds y []) [])
      (93217639*D) := by
  intro get m u cs qs E a w charge h
  obtain ⟨j,hj,c,run⟩ := node_feed hn read S k K Z B D hk t v y len pos size charge h
  have space := (sealed_space y [] hn len hj run 0 _ rfl).2
  have bound := (bundle_reserve read S k B K Z hk).trans charge
  exact bundle_final run hj (space.trans (by simp only [List.length_nil]; omega)) bound pos

#print axioms node_header
#print axioms node_feed
#print axioms node_exit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
