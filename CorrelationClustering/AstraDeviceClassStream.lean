import CorrelationClustering.AstraDeviceClassList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def classPop : Table Bool
  | false, _ => some (true,.stay,.pop,.stay,.stay)
  | true, _ => none

def classClose := seqTable classGather classPop (fun _ => false)

theorem class_close {s : Four Tape} {i : ℕ} (a t z v : Tape)
    (h : drive classGather i (.inr .next,s) = some (.inr .next,false::a,t,false::z,v)) :
    Stops classClose (.inl (.inr .next),s) (.inr true,a,t,z,v) (i+2+1+1) := by
  have endRun : Stops classGather (.inr .next,false::a,t,false::z,v)
      (.inr .done,a,false::t,z,v) 2 := ⟨rfl,rfl⟩
  have pop : Stops classPop (false,a,false::t,z,v) (true,a,t,z,v) 1 := ⟨rfl,rfl⟩
  exact seq_stops (q := classPop) (fun _ => false) (stops_after h endRun) pop

#print axioms class_close
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classStream := exchangeTable (mirrorTable (exchangeTable classClose))

def classInput (U : Finset (Fin n)) (ds : List (ClassTask n)) (a t z v : Tape) :=
  let w := classFeed U ds (false::t) a (false::z) v
  (w.2.1,w.1,w.2.2.1,w.2.2.2)

/-- The stack permutation puts the generated masks directly on stack one,
leaving stack two ready for the deduplication pass. -/
theorem class_stream (U : Finset (Fin n)) (ds : List (ClassTask n)) (h : classReady U ds)
    (a t z v : Tape) :
    ∃ i ≤ ds.length*(400*(n+2)^3)+4,
      Stops classStream (.inl (.inr .next),classInput U ds a t z v)
        (.inr true,maskJobs (ds.map (classValue U)) a,t,z,v) i := by
  obtain ⟨i,hi,g⟩ := class_list U ds h (false::t) a (false::z) v
  have r := class_close t _ z v g
  exact ⟨i+2+1+1,by omega,exchange_run (mirror_stops (exchange_run r))⟩

#print axioms class_stream
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
