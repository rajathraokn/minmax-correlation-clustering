import CorrelationClustering.AstraDeviceSeekRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def keyQueries : BitRows n → Tape → Tape
  | [], a => false::a
  | (_,x)::xs, a => true::protect x (keyQueries xs a)

def writtenIds : List (Fin n) → Tape → Tape
  | [], z => z
  | i::is, z => writtenIds is (protect (wordBits (some i)) z)

def visitRows (xs rows : BitRows n) := xs.map fun p => scanBits p.1 p.2 rows

theorem seek_list (rows xs : BitRows n) (sub : xs ⊆ rows) (a t z : Tape) :
    let out := visitRows xs rows
    ∃ k ≤ 6*(out.map Prod.snd).sum + 2*xs.length + 1,
      Stops seekKeys (.next,keyQueries xs a,keyIndex rows t,z,[])
        (.done,a,keyIndex rows t,writtenIds (out.map Prod.fst) z,[]) k := by
  induction xs generalizing z with
  | nil => exact ⟨1,by simp [visitRows],rfl,rfl⟩
  | cons p xs ih =>
    have h := seek_query p rows (keyQueries xs a) t z (sub List.mem_cons_self)
    obtain ⟨i,b,r⟩ := h
    obtain ⟨j,d,g⟩ := ih (fun _ hp => sub (List.mem_cons_of_mem _ hp))
      (protect (wordBits (some (scanBits p.1 p.2 rows).1)) z)
    refine ⟨i+j,?_,stops_after r g⟩
    simp only [visitRows,List.map_cons,List.sum_cons,List.length_cons] at d ⊢
    omega

#print axioms seek_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_batch (rows : BitRows n) (a t z : Tape) :
    ∃ k ≤ 6*((bitAnswers rows).map Prod.snd).sum + 2*rows.length + 1,
      Stops seekKeys (.next,keyQueries rows a,keyIndex rows t,z,[])
        (.done,a,keyIndex rows t,writtenIds ((bitAnswers rows).map Prod.fst) z,[]) k := by
  exact seek_list rows rows (fun _ h => h) a t z

#print axioms seek_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
