import CorrelationClustering.AstraDeviceTriangle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem triangle_load (x y a z : Tape) :
    drive selectTriangle (x.length+1) (.load,a,y,z,x) =
      some (.row,false::a,x.reverse ++ y,z,[]) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms triangle_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

def fullTests (cols rows : List (Fin n)) :=
  rows.flatMap (fun x => cols.map (packBit get u x))

def selectCost (i k : ℕ) := 2*i*k+3*k^2+3*k+(i+k+2)

theorem triangle_list (cs pre : List (Fin n)) (a z v : Tape) :
    Stops selectTriangle
      (.row,unary pre.length ++ (false::a),fullTests get u (pre ++ cs) cs,
        unary cs.length ++ (false::z),v)
      (.done,a,[],z,triangleTape get u cs ++ v) (selectCost pre.length cs.length) := by
  induction cs generalizing pre v with
  | nil =>
    have clear (k : ℕ) : drive selectTriangle (k+1)
        (.clear,unary k ++ (false::a),[],z,v) = some (.done,a,[],z,v) := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    rw [List.length_nil,show selectCost pre.length 0 = pre.length+2 by unfold selectCost; ring]
    exact ⟨clear pre.length,rfl⟩
  | cons c cs ih =>
    let f := packBit get u c
    let t := fullTests get u (pre ++ c::cs) cs
    have h := triangle_row (pre.map f) (cs.map f) a t z v (f c)
    simp only [List.length_map] at h
    have g := ih (pre ++ [c]) (cs.map f ++ v)
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at g
    have e : fullTests get u (pre ++ c::cs) (c::cs) =
        pre.map f ++ (f c::(cs.map f ++ t)) := by
      simp only [fullTests,List.flatMap_cons,List.map_append,List.map_cons,List.append_assoc,
        List.cons_append,f,t]
    rw [e,triangleTape,List.append_assoc,List.length_cons,
      show selectCost pre.length (cs.length+1) =
        2*pre.length+4*cs.length+6+selectCost (pre.length+1) cs.length by unfold selectCost; ring]
    exact stops_after h g

#print axioms triangle_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

theorem full_tests (cols rows : List (Fin n)) :
    (fullTests get u cols rows).length = rows.length*cols.length := by
  induction rows with
  | nil => simp [fullTests]
  | cons x rows ih =>
    unfold fullTests at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    ring

#print axioms full_tests
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

theorem select_triangle (a z : Tape) :
    let cs := List.finRange n
    Stops selectTriangle
      (.load,a,[],unary n ++ (false::z),(fullTests get u cs cs).reverse)
      (.done,a,[],z,triangleTape get u cs) (4*n^2+4*n+3) := by
  intro cs
  have h := triangle_load (fullTests get u cs cs).reverse [] a (unary n ++ (false::z))
  rw [List.length_reverse,full_tests,show cs.length = n by exact List.length_finRange,
    List.reverse_reverse,List.append_nil] at h
  have g := triangle_list get u cs [] a z []
  rw [show cs.length = n by exact List.length_finRange,List.length_nil,List.nil_append,List.append_nil] at g
  rw [show 4*n^2+4*n+3 = n*n+1+selectCost 0 n by unfold selectCost; ring]
  exact stops_after h g

#print axioms select_triangle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
