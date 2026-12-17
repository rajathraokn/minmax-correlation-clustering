import CorrelationClustering.AstraDeviceDepthGather

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive SpreadPC where
  | next | open | read | bit | tag | back | restore | label | clear | skip | done
  deriving Fintype

/-- In framed mode write onto the first stack. In raw mode write onto
    the fourth. The third stack holds the counter and a saved copy. -/
def spreadPos {α : Type} (frame : Bool) (a t z v : α) : Four α :=
  if frame then (v,t,z,a) else (a,t,z,v)

def spreadLoop (b : Bool) : Table SpreadPC
  | .next,(_,_,some true,_) => some (.open,.stay,.stay,.pop,.stay)
  | .open,_ => some (.read,.stay,.stay,.push false,.stay)
  | .read,(_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit,(_,some x,_,_) => some (.tag,spreadPos b .stay .pop (.push x) (.push x))
  | .tag,_ => some (.read,spreadPos b .stay .stay (.push true) (if b then .push true else .stay))
  | .read,(_,some false,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,some true,_) => some (.restore,.stay,.stay,.pop,.stay)
  | .restore,(_,_,some x,_) => some (.label,.stay,.push x,.pop,.stay)
  | .label,_ => some (.back,.stay,.push true,.stay,.stay)
  | .back,(_,_,some false,_) => some (.next,.stay,.stay,.pop,.stay)
  | .next,(_,_,some false,_) => some (.clear,.stay,.stay,.pop,.stay)
  | .clear,(_,some true,_,_) => some (.skip,.stay,.pop,.stay,.stay)
  | .skip,_ => some (.clear,.stay,.pop,.stay,.stay)
  | .clear,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

def spreadWord (b : Bool) (x : Tape) := if b then tagged x.reverse else x.reverse

theorem spread_read (b : Bool) (x a t z v : Tape) :
    drive (spreadLoop b) (3*x.length+1) (.read,spreadPos b a (protect x t) z v) =
      some (.back,spreadPos b a (false::t) (pushChunk x z) (spreadWord b x ++ v)) := by
  induction x generalizing z v with
  | nil => cases b <;> rfl
  | cons h x ih =>
    rw [show h::x = [h] ++ x from rfl,push_chunk,
      show spreadWord b ([h] ++ x) = spreadWord b x ++ spreadWord b [h] by
        cases b <;> simp [spreadWord,tagged,List.flatMap_append],
      List.append_assoc,show 3*([h] ++ x).length+1 = 3*x.length+1+3 by simp; omega]
    cases b
    · exact ih (pushChunk [h] z) (h::v)
    · exact ih (pushChunk [h] z) (true::h::v)

theorem spread_back (b : Bool) (x a t z v : Tape) :
    drive (spreadLoop b) (3*x.length+1) (.back,a,t,protect x z,v) =
      some (.next,a,pushChunk x t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons h x ih =>
    rw [show h::x = [h] ++ x from rfl,push_chunk,
      show 3*([h] ++ x).length+1 = 3*x.length+1+3 by simp; omega]
    exact ih (pushChunk [h] t)

theorem spread_clear (b : Bool) (x a t z v : Tape) :
    drive (spreadLoop b) (2*x.length+1) (.clear,a,protect x t,z,v) =
      some (.done,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons h x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

#print axioms spread_read
#print axioms spread_back
#print axioms spread_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
