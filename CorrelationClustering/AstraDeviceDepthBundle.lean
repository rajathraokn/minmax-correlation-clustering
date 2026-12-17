import CorrelationClustering.AstraDeviceBundleBounds

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def BundleExit {Q : Type} [Fintype Q] (p : Table Q) (q : Q) (x y : Tape) (m : ℕ) :=
  ∃ r i, i+1 ≤ m ∧ Stops p (q,[],[],x,[]) (r,[],[],[],y) i

theorem bundle_output {Q : Type} [Fintype Q] {p : Table Q} {q : Q} {x y : Tape} {m : ℕ}
    (h : BundleExit p q x y m) :
    Nonempty (Turing.TM2OutputsInTime (tmTable p q) x (some y) m) := by
  obtain ⟨_,_,hi,run⟩ := h
  exact turing_table run hi

theorem bundle_final {Q : Type} [Fintype Q] {p : Table Q} {q r : Q}
    {t v w y : Tape} {i N D : ℕ}
    (h : Stops p (q,[false,false,false],t,w,false::v) (r,sealTapes ([],[],[],y) []) i)
    (hi : i ≤ 5483390*D)
    (size : tapeSize (q,[false,false,false],t,w,false::v) ≤ 43867121*D)
    (hn : N ≤ D) (pos : 1 ≤ D) :
    bundleCap t v N ≤ 87734246*D ∧
    BundleExit (bundleLink p q) (.inl (.inl .first)) (bundleWord t v w) (protect y [])
      (93217639*D) := by
  simp only [tapeSize,List.length_cons,List.length_nil] at size
  have g := bundle_bounds t v D i N (by omega) hi hn pos
  exact ⟨g.1,_,_,g.2,bundle_link h⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
def depthBundle := bundleLink depthFeed (.inl .start)

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem depth_bundle (hn : 0 < n) (rank : ℕ)
    (x : Fin (boxCols (List.finRange n) rank).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (hk : countIn ≤ n+Z) :
    let read := slotQuery rank x fee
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
    let t := suffixRest read B r Z L ds
    let v := protect (passRaw ps).reverse (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 0
    let bs := packedMask S
    let qs := denseRows read
    let word := bundleWord t v (controllerWord k countIn Z bs (stretchRows qs))
    let y := protect (writtenIds (xs.map out.1) []) []
    bundleCap t v (denseCap k countIn Z bs.length qs) ≤ 87734246*D ∧
    BundleExit depthBundle (.inl (.inl .first)) word y (93217639*D) ∧
    Nonempty (Turing.TM2OutputsInTime (tmTable depthBundle (.inl (.inl .first))) word (some y) (93217639*D)) := by
  intro read k xs get p u L m M grid U ps ds f codes b H Q t v out D bs qs word y
  obtain ⟨_,_,_,i,hi,h,space⟩ := depth_feed hn rank x fee S B r countIn Z [] [] hk
  have pos : 1 ≤ D := by unfold D depthBound; dsimp only; omega
  have cap : denseCap k countIn Z bs.length qs ≤ D :=
    (bundle_reserve read S k B countIn Z hk).trans (depth_covers ..)
  have size := (space 0 _ rfl).2
  simp only [feedInput,List.append_nil] at h size
  have a := bundle_final h hi size cap pos
  unfold word qs bs read
  rw [bundle_matrix rank x fee]
  exact ⟨a.1,a.2,bundle_output a.2⟩

#print axioms bundle_output
#print axioms bundle_final
#print axioms depth_bundle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
