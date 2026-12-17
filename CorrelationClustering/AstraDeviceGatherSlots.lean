import CorrelationClustering.AstraDeviceDepthReply

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def pickSlots (addr : Fin n → Fin n → ℕ) (cs : List (Fin n)) :
    List (Fin n) → List ℕ → List ℕ
  | [],a => 1::a
  | i::xs,a => 0::((cs.map fun c => addr c i) ++ 0::pickSlots addr cs xs a)

theorem pick_slots (addr : Fin n → Fin n → ℕ) (get : Fin n → Fin n → ℚ × ℕ)
    (f : ℕ → ℚ) (h0 : f 0 = 0) (h1 : f 1 = 1) (he : ∀ c i, f (addr c i) = (get c i).1)
    (cs xs : List (Fin n)) (j : ℤ) (a : List ℕ) (b : List RadiusQuery)
    (h : a.map f = b.map Prod.fst) :
    (pickSlots addr cs xs a).map f =
      (pickQueries get cs j xs b).map Prod.fst := by
  induction xs with
  | nil => simp [pickSlots,pickQueries,h1,h,radiusTag]
  | cons i xs ih =>
    simp [pickSlots,pickQueries,Function.comp_def,h0,he,ih,radiusTag,List.append_assoc]

def gateSlots (addr : Fin n → Fin n → ℕ) (i : Fin n) :
    List (Fin n) → List ℕ → List ℕ
  | [],a => 1::a
  | c::cs,a => 0::addr c i::addr c i::gateSlots addr i cs a

theorem gate_slots (addr : Fin n → Fin n → ℕ) (get : Fin n → Fin n → ℚ × ℕ)
    (f : ℕ → ℚ) (h0 : f 0 = 0) (h1 : f 1 = 1) (he : ∀ c i, f (addr c i) = (get c i).1)
    (cs : List (Fin n)) (i : Fin n) (j : ℕ) (a : List ℕ) (b : List RadiusQuery)
    (h : a.map f = b.map Prod.fst) :
    (gateSlots addr i cs a).map f = (gateQueries get i j cs b).map Prod.fst := by
  induction cs with
  | nil => simp [gateSlots,gateQueries,h1,h,radiusTag]
  | cons c cs ih => simp [gateSlots,gateQueries,h0,he,ih,radiusTag]

def flagSlots (addr : Fin n → Fin n → ℕ) (cs : List (Fin n)) :
    List (Fin n) → List ℕ
  | [] => [1]
  | i::xs => 0::gateSlots addr i cs (flagSlots addr cs xs)

theorem flag_slots (addr : Fin n → Fin n → ℕ) (get : Fin n → Fin n → ℚ × ℕ)
    (f : ℕ → ℚ) (h0 : f 0 = 0) (h1 : f 1 = 1) (he : ∀ c i, f (addr c i) = (get c i).1)
    (cs xs : List (Fin n)) (j : ℕ) :
    (flagSlots addr cs xs).map f = (flagQueries get cs j xs).map Prod.fst := by
  induction xs with
  | nil => simp [flagSlots,flagQueries,h1,radiusTag]
  | cons i xs ih =>
    rw [flagSlots,flagQueries,List.map_cons,List.map_cons,h0,
      gate_slots addr get f h0 h1 he cs i j _ _ ih]
    rfl

#print axioms pick_slots
#print axioms gate_slots
#print axioms flag_slots
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
