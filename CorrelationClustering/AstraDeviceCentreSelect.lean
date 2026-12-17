import CorrelationClustering.AstraDeviceSiftRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_candidates (cs : List (Fin n)) (v : Tape) :
    siftWords centreWord cs v = candidates cs v := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [siftWords,candidates,ih]; rfl

#print axioms centre_candidates
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_selected (cs : List (Fin n)) (v : Tape) :
    siftSelected centreWord cs v = parcelIn (cs.map centreWord) v := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [siftSelected,List.map_cons,parcelIn,ih]

#print axioms centre_selected
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_select (p : GridPass n) (a t z v : Tape) :
    ∃ i ≤ 30*(1+n+n*labelWidth n),
      Stops sift (.start,unary n ++ (false::a),centreEnc p t,z,centreAux p v)
        (.done,a,protect (centreRow p) t,z,parcelIn (centreItems p) v) i := by
  let all := List.finRange n
  let f := fun c => decide (c ∈ p.2)
  obtain ⟨i,hi,h⟩ := sift_run centreWord f all a (protect (centreRow p) t) z v
  have e : all.map f = packedMask p.2 := (centre_mask p.2).symm
  have w := centre_width all
  rw [List.map_map] at w
  have len : all.length = n := List.length_finRange
  rw [e,show unary all.length = unary n by rw [len],centre_candidates,centre_selected] at h
  change i ≤ 30*(1+all.length+(all.map (List.length ∘ centreWord)).sum) at hi
  rw [w,len] at hi
  exact ⟨i,hi,h,rfl⟩

#print axioms centre_select
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
