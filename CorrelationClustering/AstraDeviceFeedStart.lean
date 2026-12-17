import CorrelationClustering.AstraDeviceBridgeHeader

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive HeaderFeedPC where
  | start | read | bit | tag | back | copy | done
  deriving Fintype

def feedTable : Table HeaderFeedPC
  | .start,_ => some (.read,.push false,.stay,.stay,.stay)
  | .read,(_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit,(_,_,some b,_) => some (.tag,.push b,.stay,.pop,.stay)
  | .tag,_ => some (.read,.push true,.stay,.stay,.stay)
  | .read,(_,_,some false,_) => some (.back,.stay,.stay,.pop,.stay)
  | .back,(some true,_,_,_) => some (.copy,.pop,.stay,.stay,.stay)
  | .copy,(some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | .back,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | _,_ => none

theorem feed_read (x a t z v : Tape) :
    drive feedTable (3*x.length+1) (.read,a,t,protect x z,v) =
      some (.back,pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] _ _,
      List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega]
    exact ih (true::b::a)

theorem feed_back (x a t z v : Tape) :
    drive feedTable (2*x.length+1) (.back,protect x a,t,z,v) =
      some (.done,a,x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

theorem feed_frame (x a t z v : Tape) :
    Stops feedTable (.start,a,t,protect x z,v)
      (.done,a,x ++ t,z,v) (5*x.length+3) := by
  refine ⟨?_,rfl⟩
  rw [show 5*x.length+3 = (3*x.length+1+(2*x.length+1))+1 by omega]
  change drive feedTable (3*x.length+1+(2*x.length+1)) (.read,false::a,t,protect x z,v) = _
  rw [drive_join _ (feed_read x (false::a) t z v)]
  have g := feed_back x.reverse a t z v
  rw [List.length_reverse,List.reverse_reverse,tagged_protect] at g
  exact g

def feedInput (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) (t z v : Tape) : Four Tape :=
  ([false,false,false],t,controllerWord k K Z bs xs ++ z,false::v)

theorem feed_word (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) (t z v : Tape) :
    Stops feedTable (.start,feedInput k K Z bs xs t z v)
      (.done,[false,false,false],headerResult k K Z bs xs ++ t,
        flagResult k K Z bs xs ++ false::false::false::false::z,false::v)
      (5*(headerResult k K Z bs xs).length+3) := by
  have g := feed_frame (headerResult k K Z bs xs) [false,false,false] t
    (flagResult k K Z bs xs ++ false::false::false::false::z) (false::v)
  simpa only [feedInput,controllerWord,reply_pair,tagged_protect,List.append_assoc,
    List.cons_append,List.nil_append] using g

theorem feed_start (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) (t z v : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let cs := gridCenters get S (count K Z).1 (scaleWord k Z).1.1 k
    let row := (gridSlots (slotAddress r) cs).map (slotValue x)
    let target := flagsInput cs row (flagResult k K Z (packedMask S) (List.ofFn x)) Z t z v
    Stops feedTable (.start,feedInput k K Z (packedMask S) (List.ofFn x) t z v)
      (.done,target) (5*(headerResult k K Z (packedMask S) (List.ofFn x)).length+3) ∧
    (headerResult k K Z (packedMask S) (List.ofFn x)).length ≤ target.2.1.length := by
  intro get cs row target
  have e := bridge_header r x fee S k K Z t z v
  unfold target row cs get
  rw [← e]
  refine ⟨feed_word ..,?_⟩
  simp only [List.length_append,Nat.le_add_right]

#print axioms feed_read
#print axioms feed_back
#print axioms feed_frame
#print axioms feed_word
#print axioms feed_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
