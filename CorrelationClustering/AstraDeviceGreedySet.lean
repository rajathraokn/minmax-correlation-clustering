import CorrelationClustering.AstraDeviceGreedy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

def greedySet (cs : List (Fin n)) :=
  (indexedPack (List.finRange n) get u (enumerate cs H)).1.1

def packBit (x y : Fin n) := (probeAt get 2 (256*u) y x).1

def packHit (Q : Finset (Fin n)) (x : Fin n) :=
  (meterAny (List.finRange n) Q (fun y => probeAt get 2 (256*u) y x)).1

theorem greedy_set (x : Fin n) (cs : List (Fin n)) :
    let Q := greedySet get u H cs
    greedySet get u H (x::cs) =
      if x ∈ H ∧ packHit get u Q x = false then insert x Q else Q := by
  intro Q
  by_cases hx : x ∈ H
  · have eq : enumerate (x::cs) H = x::enumerate cs H := by simp [enumerate,hx]
    rw [greedySet,eq,indexedPack]
    change (if packHit get u Q x then Q else insert x Q) = _
    cases h : packHit get u Q x <;> simp [hx]
  · have eq : enumerate (x::cs) H = enumerate cs H := by simp [enumerate,hx]
    rw [greedySet,eq,if_neg (by simp [hx])]
    rfl

#print axioms greedy_set
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

theorem greedy_subset (cs : List (Fin n)) (x : Fin n) :
    x ∈ greedySet get u H cs → x ∈ cs := by
  induction cs with
  | nil => simp [greedySet,enumerate,indexedPack]
  | cons c cs ih =>
    rw [greedy_set]
    split <;> simp only [Finset.mem_insert,List.mem_cons] <;> tauto

#print axioms greedy_subset
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

theorem greedy_hit (x : Fin n) (cs : List (Fin n)) :
    let Q := greedySet get u H cs
    (cs.any fun c => maskBit Q c && packBit get u x c) = packHit get u Q x := by
  intro Q
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,Bool.and_eq_true,maskBit_iff]
  have e : packHit get u Q x = true ↔ ∃ c ∈ Q, packBit get u x c = true := by
    simp [packHit,meterAny,meterSelect,enumerate,Finset.Nonempty,packBit]
    exact ⟨fun ⟨c,m,k,h⟩ => ⟨c,m,congrArg Prod.fst h⟩,
      fun ⟨c,m,h⟩ => ⟨c,m,_,Prod.ext h rfl⟩⟩
  rw [e]
  exact ⟨fun ⟨c,_,m,h⟩ => ⟨c,m,h⟩,
    fun ⟨c,m,h⟩ => ⟨c,greedy_subset get u H cs c m,m,h⟩⟩

#print axioms greedy_hit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

theorem greedy_cons (x : Fin n) (cs : List (Fin n)) (hx : x ∉ cs) :
    let Q := greedySet get u H cs
    let ok := maskBit H x && !(cs.any fun c => maskBit Q c && packBit get u x c)
    (x::cs).map (maskBit (greedySet get u H (x::cs))) = ok :: cs.map (maskBit Q) := by
  intro Q ok
  have hn : x ∉ Q := fun h => hx (greedy_subset get u H cs x h)
  have he : ok = true ↔ x ∈ H ∧ packHit get u Q x = false := by
    unfold ok Q
    rw [greedy_hit,Bool.and_eq_true,maskBit_iff]
    simp
  rw [List.map_cons,greedy_set]
  congr 1
  · rw [Bool.eq_iff_iff,he,maskBit_iff]
    change x ∈ (if x ∈ H ∧ packHit get u Q x = false then insert x Q else Q) ↔ _
    split <;> simp_all
  · apply List.map_inj_left.mpr
    intro c hc
    have ne : c ≠ x := by rintro rfl; contradiction
    rw [Bool.eq_iff_iff,maskBit_iff,maskBit_iff]
    split <;> simp [Q,ne]

#print axioms greedy_cons
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
