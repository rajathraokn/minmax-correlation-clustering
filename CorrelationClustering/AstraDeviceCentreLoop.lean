import CorrelationClustering.AstraDeviceSeriesBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreLoop := series centrePass (.inl (.inl .start))

theorem centre_loop (ps : List (GridPass n)) (a t z v : Tape) :
    ∃ i ≤ ps.length*(100*(n+2)^3)+1, Stops centreLoop
      (.inr false,a,seriesFeed centreEnc ps t,z,seriesAux centreAux ps v)
      (.inr true,unary (classTasks ps).length ++ a,t,classRows (classTasks ps) z,v) i := by
  obtain ⟨i,hi,h⟩ := series_batch centrePass (.inl (.inl .start)) centreBill centreCount
    centreEnc centreAux centreOut centre_pass ps a t z v
  rw [centre_batch,centre_fold] at h
  exact ⟨i,hi.trans (centre_time ps),h⟩

#print axioms centre_loop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centrePrepare := seqTable centreLoop centreSeal (fun _ => CentreSealPC.start)

def centreInput (ps : List (GridPass n)) (U : Finset (Fin n)) (t z v : Tape) : Four Tape :=
  ([false],seriesFeed centreEnc ps (protect (packedMask U).reverse (false::t)),
    false::z,seriesAux centreAux ps v)

theorem centre_prepare (ps : List (GridPass n)) (U : Finset (Fin n)) (t z v : Tape) :
    ∃ i ≤ centreCharge n ps.length, Stops centrePrepare
      (.inl (.inr false),centreInput ps U t z v)
      (.inr .done,classCompact U (classTasks ps) t z v) i := by
  obtain ⟨i,hi,h⟩ := centre_loop ps [false] (protect (packedMask U).reverse (false::t)) (false::z) v
  have g := centre_seal (packedMask U) (unary (classTasks ps).length ++ [false])
    (false::t) (classRows (classTasks ps) (false::z)) v
  rw [show (packedMask U).length = n by simp [packedMask]] at g
  exact ⟨i+1+(3*n+2),by unfold centreCharge; omega,
    seq_stops (q := centreSeal) (fun _ => .start) h g⟩

#print axioms centre_prepare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
