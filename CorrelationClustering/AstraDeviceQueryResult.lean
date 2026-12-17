import CorrelationClustering.AstraDeviceWinFlags

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def pickBlock (n : ℕ) (cs : List ℕ) (i : ℕ) :=
  [0] ++ (cs.map fun c => squareIndex n c i + 2) ++ [0]

def gateBlock (n : ℕ) (cs : List ℕ) (i : ℕ) :=
  [0] ++ (cs.flatMap fun c => [0,squareIndex n c i + 2,squareIndex n c i + 2]) ++ [1]

def querySlots (n : ℕ) (cs : List ℕ) :=
  ((List.range n).reverse.flatMap (pickBlock n cs) ++ [1]) ++
    ((List.range n).flatMap (gateBlock n cs) ++ [1])

def queryRow (n : ℕ) (cs : List ℕ) (xs : List ℚ) :=
  (querySlots n cs).map fun i => ((0 : ℚ)::1::xs)[i]?.getD 0

theorem query_offset (r : ℕ) (c i : Fin n) :
    slotAddress r c i = squareIndex n c.val i.val + 2 := by
  exact congrArg (· + 2) (offset_index r c i)

theorem query_gate (r : ℕ) (cs : List (Fin n)) (i : Fin n) (a : List ℕ) :
    0::gateSlots (slotAddress r) i cs a = gateBlock n (cs.map Fin.val) i.val ++ a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [gateBlock,gateSlots,List.map_cons,List.flatMap_cons,query_offset,
      List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
    exact congrArg (fun t => 0::0::(squareIndex n c.val i.val+2)::(squareIndex n c.val i.val+2)::t)
      (List.cons.inj ih).2

theorem query_gates (r : ℕ) (cs ys : List (Fin n)) :
    flagSlots (slotAddress r) cs ys =
      (ys.map Fin.val).flatMap (gateBlock n (cs.map Fin.val)) ++ [1] := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [flagSlots,query_gate,ih,List.map_cons,List.flatMap_cons,List.append_assoc]

theorem query_picks (r : ℕ) (cs ys : List (Fin n)) (a : List ℕ) :
    pickSlots (slotAddress r) cs ys a =
      (ys.map Fin.val).flatMap (pickBlock n (cs.map Fin.val)) ++ (1::a) := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    simp only [pickSlots,ih,List.map_cons,List.flatMap_cons,pickBlock,List.map_map,
      Function.comp_def,query_offset,List.append_assoc,List.cons_append,List.nil_append]

theorem query_slots (r : ℕ) (cs : List (Fin n)) :
    querySlots n (cs.map Fin.val) = gridSlots (slotAddress r) cs := by
  simp only [querySlots,gridSlots,query_picks,query_gates,List.map_reverse,List.map_coe_finRange,
    List.append_assoc,List.cons_append,List.nil_append]

theorem query_row (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (cs : List (Fin n)) :
    queryRow n (cs.map Fin.val) (List.ofFn v) =
      (gridSlots (slotAddress r) cs).map (slotValue v) := by
  rw [queryRow,query_slots r]
  rfl

def orderedRow (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) :=
  queryRow bs.length (orderedIds k K Z bs xs) xs

theorem query_result (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    orderedRow k K Z (packedMask S) (List.ofFn v) =
      (gridQueries get S m u k).map Prod.fst := by
  intro get m u
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [orderedRow,len,win_flags r v fee,query_row]
  exact (gather_grid r v fee S m u k).1

#print axioms query_offset
#print axioms query_gate
#print axioms query_gates
#print axioms query_picks
#print axioms query_slots
#print axioms query_row
#print axioms query_result
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
