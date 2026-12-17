import CorrelationClustering.AstraDeviceChildRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive JobPC where
  | start | read | bit | tag | write | copy | mark | scan (hit : Bool)
  | check (hit same : Bool) | pair (hit same : Bool) | both (hit same : Bool)
  | rewind (hit : Bool) | take (hit : Bool) | put (hit : Bool)
  | back (hit : Bool) | restore (hit : Bool) | pull (hit : Bool) | push (hit : Bool)
  | drop | skip | done
  deriving Fintype

/-- Tentatively push a job on stack two. Compare with all later jobs,
restoring the unread suffix before committing or discarding this job. -/
def jobMachine : Table JobPC
  | .start, (some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .start, (some true,_,_,_) => some (.read,.pop,.stay,.push false,.stay)
  | .read, (some true,_,_,_) => some (.bit,.pop,.stay,.stay,.stay)
  | .bit, (some b,_,_,_) => some (.tag,.pop,.stay,.push b,.stay)
  | .tag, _ => some (.read,.stay,.stay,.push true,.stay)
  | .read, (some false,_,_,_) => some (.write,.pop,.push false,.stay,.stay)
  | .write, (_,_,some true,_) => some (.copy,.stay,.stay,.pop,.stay)
  | .copy, (_,_,some b,_) => some (.mark,.stay,.push b,.pop,.stay)
  | .mark, _ => some (.write,.stay,.push true,.stay,.stay)
  | .write, (_,_,some false,_) => some (.scan false,.stay,.stay,.pop,.push false)
  | .scan h, (some true,_,_,_) => some (.check h true,.pop,.stay,.push false,.push false)
  | .check h s, (some true,some true,_,_) => some (.pair h s,.pop,.pop,.stay,.stay)
  | .pair h s, (some b,some c,_,_) => some (.both h (s && (b == c)),.pop,.pop,.push c,.push b)
  | .both h s, _ => some (.check h s,.stay,.stay,.push true,.push true)
  | .check h s, (some false,some false,_,_) => some (.rewind (h || s),.pop,.stay,.stay,.push true)
  | .rewind h, (_,_,some true,_) => some (.take h,.stay,.stay,.pop,.stay)
  | .take h, (_,_,some b,_) => some (.put h,.stay,.push b,.pop,.stay)
  | .put h, _ => some (.rewind h,.stay,.push true,.stay,.stay)
  | .rewind h, (_,_,some false,_) => some (.scan h,.stay,.stay,.pop,.stay)
  | .scan h, (some false,_,_,_) => some (.back h,.stay,.stay,.stay,.stay)
  | .back h, (_,_,_,some true) => some (.restore h,.push false,.stay,.stay,.pop)
  | .restore h, (_,_,_,some true) => some (.pull h,.stay,.stay,.stay,.pop)
  | .pull h, (_,_,_,some b) => some (.push h,.push b,.stay,.stay,.pop)
  | .push h, _ => some (.restore h,.push true,.stay,.stay,.stay)
  | .restore h, (_,_,_,some false) => some (.back h,.push true,.stay,.stay,.pop)
  | .back false, (_,_,_,some false) => some (.start,.stay,.push true,.stay,.pop)
  | .back true, (_,_,_,some false) => some (.drop,.stay,.stay,.stay,.pop)
  | .drop, (_,some true,_,_) => some (.skip,.stay,.pop,.stay,.stay)
  | .skip, _ => some (.drop,.stay,.pop,.stay,.stay)
  | .drop, (_,some false,_,_) => some (.start,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem job_read (x a t z v : Tape) :
    drive jobMachine (3*x.length+1) (.read,protect x a,t,z,v) =
      some (.write,a,false::t,pushChunk x z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::z)

#print axioms job_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_write (x a t z v : Tape) :
    drive jobMachine (3*x.length+1) (.write,a,t,protect x z,v) =
      some (.scan false,a,pushChunk x t,z,false::v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::t)

#print axioms job_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_load (x a t z v : Tape) :
    drive jobMachine (6*x.length+3) (.start,true::protect x a,t,z,v) =
      some (.scan false,a,protect x t,z,false::v) := by
  have r := job_read x a t (false::z) v
  have w := job_write x.reverse a (false::t) z v
  rw [pushChunk,← tagged_protect] at r
  rw [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at w
  rw [show 6*x.length+3 = (3*x.length+1+(3*x.length+1))+1 by omega]
  exact (drive_join _ r _).trans w

#print axioms job_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
