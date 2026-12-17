import CorrelationClustering.AstraDeviceScaleFlags

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- The two fixed requests are formatting bits, independent of the scale. -/
def radiusTag (b : Bool) : RadiusQuery := (if b then 0 else 1,0)

theorem radius_tag (b : Bool) (d : ℕ) : radiusBit d (radiusTag b) = b := by
  cases b <;> simp [radiusBit,radiusTag,test_eq]

def pickQueries (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j : ℤ) :
    List (Fin n) → List RadiusQuery → List RadiusQuery
  | [],a => radiusTag false::a
  | i::xs,a => radiusTag true::((cs.map fun c => ((get c i).1,j)) ++
      radiusTag true::pickQueries get cs j xs a)

theorem pick_queries (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j : ℤ)
    (xs : List (Fin n)) (a : List RadiusQuery) (d : ℕ) :
    (pickQueries get cs j xs a).map (radiusBit d) =
      pickFeed (xs.map fun i => centerFlags cs (probeAt get j d i)) (a.map (radiusBit d)) := by
  induction xs with
  | nil => simp only [pickQueries,List.map_cons,radius_tag,List.map_nil,pickFeed]
  | cons i xs ih =>
    simp only [pickQueries,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      radius_tag,ih,pickFeed,centerFlags,List.append_assoc,List.singleton_append]
    rfl

def gateQueries (get : Fin n → Fin n → ℚ × ℕ) (i : Fin n) (j : ℕ) :
    List (Fin n) → List RadiusQuery → List RadiusQuery
  | [],a => radiusTag false::a
  | c::cs,a => radiusTag true::((get c i).1,(neighbors j).1.2)::
      ((get c i).1,(neighbors j).1.1)::gateQueries get i j cs a

theorem gate_queries (get : Fin n → Fin n → ℚ × ℕ) (i : Fin n) (j : ℕ)
    (cs : List (Fin n)) (a : List RadiusQuery) (d : ℕ) :
    (gateQueries get i j cs a).map (radiusBit d) =
      ringCells (cs.map fun c => ((probeAt get (neighbors j).1.2 d i c).1,
        (probeAt get (neighbors j).1.1 d i c).1)) (a.map (radiusBit d)) := by
  induction cs with
  | nil => simp only [gateQueries,List.map_cons,radius_tag,List.map_nil,ringCells]
  | cons c cs ih =>
    simp only [gateQueries,List.map_cons,radius_tag,ih,ringCells]
    rfl

def flagQueries (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j : ℕ) :
    List (Fin n) → List RadiusQuery
  | [] => [radiusTag false]
  | i::xs => radiusTag true::gateQueries get i j cs (flagQueries get cs j xs)

theorem flag_queries (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j : ℕ)
    (xs : List (Fin n)) (d : ℕ) :
    (flagQueries get cs j xs).map (radiusBit d) =
      flagStream (xs.map fun i => cs.map fun c => ((probeAt get (neighbors j).1.2 d i c).1,
        (probeAt get (neighbors j).1.1 d i c).1)) [] := by
  induction xs with
  | nil => simp only [flagQueries,List.map_cons,radius_tag,List.map_nil,flagStream]
  | cons i xs ih => rw [flagQueries,List.map_cons,radius_tag,gate_queries,ih,List.map_cons,flagStream]

#print axioms radius_tag
#print axioms pick_queries
#print axioms gate_queries
#print axioms flag_queries
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
