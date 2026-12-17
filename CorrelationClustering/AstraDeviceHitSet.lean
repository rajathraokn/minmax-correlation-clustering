import CorrelationClustering.AstraDeviceHitSweep

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_select (S : Finset (Fin n)) (f : Fin n → Bool × ℕ) (j : Fin n) :
    j ∈ (meterSelect (List.finRange n) S f).1 ↔ j ∈ S ∧ (f j).1 = true := by
  simp only [meterSelect,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨r,⟨⟨x,hx,rfl⟩,hp⟩,rfl⟩
    exact ⟨of_decide_eq_true (List.mem_filter.mp hx).2,hp⟩
  · rintro ⟨hj,hp⟩
    exact ⟨(j,f j),⟨⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hj⟩,rfl⟩,hp⟩,rfl⟩

#print axioms hit_select
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_any (S : Finset (Fin n)) (f : Fin n → Bool × ℕ) :
    (meterAny (List.finRange n) S f).1 = true ↔ ∃ i ∈ S, (f i).1 = true := by
  simp only [meterAny,decide_eq_true_eq,Finset.Nonempty,hit_select]

#print axioms hit_any
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitSet (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ) :=
  let xs := List.finRange n
  (meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)))).1

theorem hit_set (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ) :
    sweepHits (maskBit S) (maskBit U) (hitTest get u) (List.finRange n) (fun _ => false) =
      maskBit (hitSet get S U u) := by
  funext j
  rw [Bool.eq_iff_iff,hit_sweep_iff,maskBit_iff]
  simp only [hitSet,hit_select,hit_any,maskBit_iff,List.mem_finRange,true_and,
    Bool.false_eq_true,false_or]
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  by_cases h : i ∈ U
  · simp [h,(maskBit_iff U i).mpr h]
  · have e := Bool.eq_false_iff.mpr (mt (maskBit_iff U i).mp h)
    simp [h,e,hitTest]

#print axioms hit_set
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_final (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) :
    retainFinal (List.nodup_finRange n) get S U u p f =
      retainAttach (List.nodup_finRange n) U (hitSet get S U u) p f := by
  rfl

#print axioms hit_final
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
