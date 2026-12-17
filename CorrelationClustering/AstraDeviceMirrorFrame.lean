import CorrelationClustering.AstraDeviceChildFromArray

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive MirrorPC where
  | start | scan | copy | tag | back | bit | flag | done
  deriving Fintype, DecidableEq

/-- Duplicate a protected frame in reverse order above stack three.
The fourth stack holds a temporary copy used to restore stack one. -/
def mirrorFrame : Table MirrorPC
  | .start,_ => some (.scan,.stay,.stay,.push false,.push false)
  | .scan,(some true,_,_,_) => some (.copy,.pop,.stay,.stay,.stay)
  | .copy,(some b,_,_,_) => some (.tag,.pop,.stay,.push b,.push b)
  | .tag,_ => some (.scan,.stay,.stay,.push true,.push true)
  | .scan,(some false,_,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit,(_,_,_,some b) => some (.flag,.push b,.stay,.stay,.pop)
  | .flag,_ => some (.back,.push true,.stay,.stay,.stay)
  | .back,(_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | _,_ => none

theorem mirror_scan (x y a t z v : Tape) :
    drive mirrorFrame (3*x.length+1) (.scan,protect x a,t,protect y z,protect y v) =
      some (.back,false::a,t,protect (x.reverse ++ y) z,protect (x.reverse ++ y) v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem mirror_back (x y a t z v : Tape) :
    drive mirrorFrame (3*x.length+1) (.back,protect y a,t,z,protect x v) =
      some (.done,protect (x.reverse ++ y) a,t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem mirror_run (x a t z v : Tape) :
    Stops mirrorFrame (.start,protect x a,t,z,v)
      (.done,protect x a,t,protect x.reverse z,v) (6*x.length+3) := by
  have h := mirror_scan x [] a t z v
  have g := mirror_back x.reverse [] a t (protect x.reverse z) v
  rw [List.append_nil] at h
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  rw [show 6*x.length+3 = ((3*x.length+1)+(3*x.length+1))+1 by omega]
  exact ⟨(drive_join mirrorFrame h _).trans g,rfl⟩

theorem mirror_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (s : LabelSource n (Option (Fin n))) (prev : RetainTable n) (z : Tape) :
    Stops mirrorFrame (.start,tableStart read Z ps S U s (blocksFeed (childBlocks prev) z))
      (.done,tableStart read Z ps S U s (childTail S prev z)) (6*n+3) := by
  have h := mirror_run (packedMask S) (protect (passRaw ps).reverse [])
    (protect (packedMask U) (scaleTape Z)) (blocksFeed (childBlocks prev) z)
    (protect (rawTable s) (matrixInput read))
  rw [show (packedMask S).length = n by simp [packedMask]] at h
  exact h

#print axioms mirror_scan
#print axioms mirror_back
#print axioms mirror_run
#print axioms mirror_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
