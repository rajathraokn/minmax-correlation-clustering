import CorrelationClustering.AstraDeviceGreedySet

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

def triangleTape : List (Fin n) → Tape
  | [] => []
  | c::cs => triangleTape cs ++ cs.map (packBit get u c)

theorem greedy_list (cs : List (Fin n)) (nd : cs.Nodup) (a t z v : Tape) :
    drive greedyTable (3*cs.length^2+4*cs.length)
      (.next,passBits (cs.map (maskBit H)) a,false::t,false::z,triangleTape get u cs ++ v) =
      some (.next,a,protect (cs.map (maskBit (greedySet get u H cs))) t,
        protect (cs.map (maskBit H)) z,v) := by
  induction cs generalizing a v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    have first := ih nd (true::maskBit H c::a) (cs.map (packBit get u c) ++ v)
    rw [List.length_cons,show 3*(cs.length+1)^2+4*(cs.length+1) =
      (3*cs.length^2+4*cs.length)+(6*cs.length+7) by ring,triangleTape,List.append_assoc,
      List.map_cons,passBits,drive_join _ first,greedy_cons get u H c cs hx]
    exact greedy_one _ _ _ _ _ _ _ _

#print axioms greedy_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

def greedyTime (n : ℕ) := 3*n^2+4*n+2

theorem greedy_run (t z v : Tape) :
    let cs := List.finRange n
    Stops greedyTable (.start,protect (packedMask H).reverse [],t,z,triangleTape get u cs ++ v)
      (.done,[],protect (packedMask (greedySet get u H cs)) t,protect (packedMask H) z,v)
      (greedyTime n) := by
  intro cs
  have g := greedy_list get u H (List.finRange n) (List.nodup_finRange n) [false] t z v
  rw [List.length_finRange,show [false] = false::([] : Tape) by rfl,pass_bits] at g
  let k := 3*n^2+4*n
  have h : drive greedyTable 1
      (.start,protect (packedMask H).reverse [],t,z,triangleTape get u cs ++ v) =
      some (.next,protect (packedMask H).reverse [],false::t,false::z,triangleTape get u cs ++ v) := rfl
  rw [show greedyTime n = 1+(k+1) by unfold k greedyTime; omega]
  exact stops_after h (stops_after g ⟨rfl,rfl⟩)

#print axioms greedy_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

theorem triangle_length (cs : List (Fin n)) :
    2*(triangleTape get u cs).length+cs.length = cs.length^2 := by
  induction cs with
  | nil => simp [triangleTape]
  | cons c cs ih =>
    rw [triangleTape,List.length_append,List.length_map,List.length_cons]
    nlinarith

#print axioms triangle_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
