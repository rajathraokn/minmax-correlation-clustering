import CorrelationClustering.AstraDeviceSeries

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]
variable {α : Type}

def seriesFeed (enc : α → Tape → Tape) : List α → Tape → Tape
  | [], t => false::t
  | d::ds, t => true::enc d (seriesFeed enc ds t)

def seriesAux (aux : α → Tape → Tape) : List α → Tape → Tape
  | [], v => v
  | d::ds, v => aux d (seriesAux aux ds v)

theorem series_batch (p : Table Q) (entry : Q) (cost count : α → ℕ)
    (enc aux out : α → Tape → Tape)
    (h : ∀ d a t z v, ∃ i ≤ cost d, ∃ q, Stops p (entry,a,enc d t,z,aux d v)
      (q,unary (count d) ++ a,t,out d z,v) i)
    (ds : List α) (a t z v : Tape) :
    ∃ i ≤ (ds.map cost).sum + 2*ds.length + 1,
      Stops (series p entry) (.inr false,a,seriesFeed enc ds t,z,seriesAux aux ds v)
        (.inr true,unary (ds.map count).sum ++ a,t,ds.foldl (fun w d => out d w) z,v) i := by
  induction ds generalizing a z with
  | nil => exact ⟨1,by simp,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨i,hi,q,g⟩ := h d a (seriesFeed enc ds t) z (seriesAux aux ds v)
    obtain ⟨j,hj,r⟩ := ih (unary (count d) ++ a) (out d z)
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.foldl_cons]
    rw [Nat.add_comm (count d),unary,List.replicate_add,List.append_assoc]
    exact ⟨i+2+j,by omega,stops_after (series_one g) r⟩

#print axioms series_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
