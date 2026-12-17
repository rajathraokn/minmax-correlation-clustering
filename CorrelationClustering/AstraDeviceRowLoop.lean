import CorrelationClustering.AstraDeviceRowPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def passStream : List Tape → Tape
  | [] => [false]
  | a::xs => true::protect a (passStream xs)

def pushPass (x t a z : Tape) := protect (a ++ t).reverse (protect x (true::z))

def packCost (x t a : Tape) := 6*x.length+3*a.length+4*t.length+8

theorem row_one (x t a z u : Tape) (xs : List Tape) :
    drive rowPack (packCost x t a)
      (.next,protect x.reverse t,passStream (a::xs),z,u) =
      some (.next,protect x.reverse t,passStream xs,pushPass x t a z,true::u) := by
  let s := passStream xs
  let v := protect x (true::z)
  let r := protect x u
  have start : drive rowPack 2 (.next,protect x.reverse t,passStream (a::xs),z,u) =
      some (.word,protect x.reverse t,protect a s,protect [] (true::z),protect [] u) := rfl
  have b := row_word x.reverse [] t (protect a s) (true::z) u
  have c := row_part a [] t s v r
  have d := row_pool t a.reverse [] s v r
  have e := row_back t.reverse [] s (pushPass x t a z) r
  have f := row_reset x [] t s (pushPass x t a z) u
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at b c d e f
  simp only [pushPass,List.reverse_append] at e f ⊢
  rw [show packCost x t a = 2+((3*x.length+1)+((3*a.length+1)+((2*t.length+1)+
    ((2*t.length+1)+(3*x.length+2))))) by unfold packCost; omega,
    drive_join _ start,drive_join _ b,drive_join _ c,drive_join _ d]
  exact (drive_join rowPack e (3*x.length+2)).trans f

#print axioms row_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def passStack (x t : Tape) (xs : List Tape) (z : Tape) :=
  xs.foldl (fun w a => pushPass x t a w) z

theorem row_loop (x t z u : Tape) (xs : List Tape) :
    drive rowPack (xs.map (packCost x t)).sum (.next,protect x.reverse t,passStream xs,z,u) =
      some (.next,protect x.reverse t,[false],passStack x t xs z,unary xs.length ++ u) := by
  induction xs generalizing z u with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,drive_join _ (row_one x t a z u xs)]
    rw [List.length_cons,show unary (xs.length+1) = unary xs.length ++ [true] by
      unfold unary; rw [List.replicate_add]; rfl]
    simp only [List.append_assoc,List.singleton_append]
    exact ih _ _

#print axioms row_loop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def rowPackCost (x t : Tape) (xs : List Tape) :=
  (xs.map (packCost x t)).sum + 2*x.length+t.length+4

theorem row_pack (x t u : Tape) (xs : List Tape) :
    Stops rowPack (.start,protect x.reverse t,passStream xs,[],u)
      (.done,[],[],passStack x t xs [],unary xs.length ++ (false::u)) (rowPackCost x t xs) := by
  let z := passStack x t xs []
  let v := unary xs.length ++ (false::u)
  have erase (a : Tape) : Stops rowPack (.erase,a,[],z,v) (.done,[],[],z,v) (a.length+1) := by
    induction a with
    | nil => exact ⟨rfl,rfl⟩
    | cons b a ih => exact ⟨ih.1,rfl⟩
  have endRun : Stops rowPack (.next,protect x.reverse t,[false],z,v) (.done,[],[],z,v)
      ((protect x.reverse t).length+2) := ⟨(erase _).1,rfl⟩
  rw [protect_length,List.length_reverse] at endRun
  have start : drive rowPack 1 (.start,protect x.reverse t,passStream xs,[],u) =
      some (.next,protect x.reverse t,passStream xs,[],false::u) := rfl
  rw [show rowPackCost x t xs =
    1+((xs.map (packCost x t)).sum+(2*x.length+1+t.length+2)) by unfold rowPackCost; omega]
  exact stops_after start (stops_after (row_loop x t [] (false::u) xs) endRun)

#print axioms row_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
