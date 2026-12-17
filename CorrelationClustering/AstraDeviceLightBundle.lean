import CorrelationClustering.AstraDeviceLaunchStream
import CorrelationClustering.AstraDeviceWrapFeed
import CorrelationClustering.AstraDeviceDepthShared

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive CloseFeedPC where
  | drop | erase | left | grab | put | right | fetch | mark | clear | done
  deriving Fintype

def closeFeed : Table CloseFeedPC
  | .drop,(some true,_,_,_) => some (.erase,.pop,.stay,.stay,.stay)
  | .erase,_ => some (.drop,.pop,.stay,.stay,.stay)
  | .drop,(some false,_,_,_) => some (.left,.pop,.stay,.push false,.stay)
  | .left,(_,some true,_,_) => some (.grab,.stay,.pop,.stay,.stay)
  | .grab,(_,some b,_,_) => some (.put,.stay,.pop,.push b,.stay)
  | .put,_ => some (.left,.stay,.stay,.push true,.stay)
  | .left,(_,some false,_,_) => some (.right,.stay,.stay,.stay,.stay)
  | .right,(_,_,_,some true) => some (.fetch,.stay,.stay,.stay,.pop)
  | .fetch,(_,_,_,some b) => some (.mark,.stay,.push b,.stay,.pop)
  | .mark,_ => some (.right,.stay,.push true,.stay,.stay)
  | .right,(_,_,_,some false) => some (.clear,.stay,.stay,.stay,.pop)
  | .clear,_ => some (.done,.stay,.stay,.stay,.pop)
  | _,_ => none

theorem close_drop (x a t z v : Tape) :
    drive closeFeed (2*x.length+1) (.drop,protect x a,t,z,v) =
      some (.left,a,t,protect [] z,v) := by
  induction x with
  | nil => rfl
  | cons _ x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih

theorem close_scan (x y a t z v : Tape) :
    drive closeFeed (3*x.length+1) (.left,a,protect x t,protect y z,v) =
      some (.right,a,false::t,protect (x.reverse++y) z,v) ∧
    drive closeFeed (3*x.length+1) (.right,a,protect y t,z,protect x v) =
      some (.clear,a,protect (x.reverse++y) t,z,v) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem close_feed (w x y a z v : Tape) :
    Stops closeFeed (.drop,protect w.reverse a,protect x [],z,protect y.reverse (false::v))
      (.done,a,protect y [],protect x.reverse z,v)
      (2*w.length+3*x.length+3*y.length+4) := by
  have h := close_drop w.reverse a (protect x []) z (protect y.reverse (false::v))
  have g := (close_scan x [] a [] z (protect y.reverse (false::v))).1
  have r := (close_scan y.reverse [] a [] (protect x.reverse z) (false::v)).2
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h g r
  change drive closeFeed _ (.right,a,false::[],_,_) = _ at r
  refine ⟨?_,rfl⟩
  rw [show 2*w.length+3*x.length+3*y.length+4 =
    2*w.length+1+(3*x.length+1+(3*y.length+1+1)) by omega,
    drive_join _ h,drive_join _ g,drive_join _ r]
  rfl

def makeLightFeed := seqTable launchStream
  (seqTable wrapFeed closeFeed (fun _ => .drop)) (fun _ => .inl .start)

theorem make_light_feed (hn : 0 < n) (ds : List (Finset (Fin n))) (Z : ℕ) (x z v : Tape) :
    let a := protect (unary n) []
    let y := scaleTape Z
    let w := scaleTape (lightZ (rounds n) Z)
    let feed := scaleStream ds w []
    let input := (a,protect y (maskStream ds.reverse (protect x [])),z,v)
    let output := (a,protect y [],protect x.reverse (protect (protect feed []).reverse z),v)
    ∃ i ≤ 1200*(n+rounds n*Z+1)+7*feed.length+3*x.length,
      Stops makeLightFeed (.inl (.inl (.inl (.inl false))),input) (.inr (.inr .done),output) i := by
  intro a y w feed input output
  obtain ⟨i,hi,h⟩ := launch_stream hn ds Z (protect x []) z v
  have g := wrap_feed ds w (protect w.reverse a) (protect x []) z (protect y.reverse (false::v))
  have r := close_feed w x y a (protect (protect feed []).reverse z) v
  have tail := seq_stops (q := closeFeed) (fun _ => .drop) g r
  have run := seq_stops (q := seqTable wrapFeed closeFeed (fun _ => .drop))
    (fun _ => .inl .start) h tail
  have le : Z ≤ rounds n*Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have size : y.length ≤ 2*Z+1 := (light_widths n Z).1
  have narrow : w.length ≤ 2*(rounds n*Z+19)+1 := (light_widths n Z).2
  refine ⟨_,?_,run⟩
  change i ≤ 1000*(n+rounds n*Z+1)+3*feed.length at hi
  unfold feed at hi ⊢
  omega

def childMaskAt (read : Query (Fin n)) (B r L : ℕ) (S : Finset (Fin n)) :=
  (siblingGrid read B r L L S).1.2

theorem child_stream (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n))) (z : Tape) :
    scaleStream (ds.map (childMaskAt read B r L)) (scaleTape L) [] =
      (siblingFeed (siblingArgs read B r L L) ds z).2.1 := by
  induction ds with
  | nil => rfl
  | cons S ds ih =>
    simp only [scaleStream,siblingFeed,List.map_cons,seriesFeed] at ih ⊢
    rw [ih]
    rfl

def lightBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (U : Finset (Fin n)) (w v : Tape) : Four Tape :=
  let g := siblingFeed (siblingArgs read B r L L) ds (childBuffer U w)
  let c := protect g.2.2.1 (wordBits (n := n) none)
  let d := protect g.2.2.2 (protect (passRaw ps).reverse (matrixInput read))
  let masks := ds.map (childMaskAt read B r L)
  (protect (unary n) [],protect (scaleTape Z) (maskStream masks.reverse (protect (protect g.1 []) [])),
    protect d.reverse (protect c []),v)

theorem light_bundle (hn : 0 < n) (read : Query (Fin n)) (B r Z : ℕ)
    (ds : List (Finset (Fin n))) (ps : List (GridPass n)) (U : Finset (Fin n)) (w v : Tape) :
    let L := (scaleWord (startWord n r).1.1 Z).1.2.1
    let g := siblingFeed (siblingArgs read B r L L) ds (childBuffer U w)
    let target := bundle g ps Z (matrixInput read) v
    ∃ i ≤ 1200*(n+rounds n*Z+1)+7*tapeSize ((),target),
      Stops makeLightFeed (.inl (.inl (.inl (.inl false))),lightBundle read B r Z L ds ps U w v)
        (.inr (.inr .done),target) i := by
  intro L g target
  let c := protect g.2.2.1 (wordBits (n := n) none)
  let d := protect g.2.2.2 (protect (passRaw ps).reverse (matrixInput read))
  have e : lightZ (rounds n) Z = L := by unfold L; rw [(startWord_spec n r).1,scaleWord_eq]
  have ok := make_light_feed hn (ds.map (childMaskAt read B r L)) Z (protect g.1 [])
    (protect d.reverse (protect c [])) v
  dsimp only at ok
  rw [e,child_stream read B r L ds (childBuffer U w)] at ok
  obtain ⟨i,hi,h⟩ := ok
  refine ⟨i,hi.trans ?_,h⟩
  change _ + 7*g.2.1.length + _ ≤ _
  dsimp only [target,bundle,onceTapes,supplyTape,tapeSize]
  simp only [protect_length,List.length_reverse,List.length_nil]
  omega

#print axioms close_drop
#print axioms close_scan
#print axioms close_feed
#print axioms make_light_feed
#print axioms child_stream
#print axioms light_bundle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
