import CorrelationClustering.AstraDeviceChildZipRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def wireAnswers (f : Fin n → Fin n) (xs : List (Fin n)) :=
  xs.map fun i => wordBits (some i) ++ wordBits (some (f i))

theorem child_zip_list (f : Fin n → Fin n) (xs : List (Fin n)) (a t : Tape) :
    drive zipRows (xs.length*(10*labelWidth n+6)+1)
      (.next,a,idStream (xs.map f) t,[],idStream xs []) =
        some (.out,(rawRows (wireAnswers f xs.reverse) []).reverse ++ a,false::t,[],[]) := by
  induction xs generalizing a with
  | nil => rw [List.length_nil,zero_mul]; rfl
  | cons i xs ih =>
    let x := wordBits (some i)
    let y := wordBits (some (f i))
    have step := child_zip_row x y a (idStream (xs.map f) t) (idStream xs [])
    rw [show 5*(x.length+y.length)+6 = 10*labelWidth n+6 by
      simp only [x,y,wordBits,field_length]; omega] at step
    have e : wireAnswers f (i::xs).reverse = wireAnswers f xs.reverse ++ [x ++ y] := by
      rw [List.reverse_cons,wireAnswers,List.map_append]; rfl
    rw [e,child_raw_last,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_ * _),Nat.add_assoc]
    exact (drive_join _ step _).trans (ih _)

#print axioms child_zip_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_zip_out (a t : Tape) :
    Stops zipRows (.out,a,t,[],[]) (.done,[],true::(a.reverse ++ t),[],[]) (a.length+1) := by
  induction a generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::t)).1,rfl⟩

#print axioms child_zip_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_raw_length (f : Fin n → Fin n) (xs : List (Fin n)) (t : Tape) :
    (rawRows (wireAnswers f xs) t).length = xs.length*(4*labelWidth n+2)+t.length := by
  induction xs generalizing t with
  | nil => simp [wireAnswers,rawRows]
  | cons i xs ih =>
    unfold wireAnswers at ih ⊢
    rw [List.map_cons,rawRows,ih,List.length_cons,List.length_cons,Nat.succ_mul xs.length]
    simp only [List.length_cons,protect_length,List.length_reverse,List.length_append,
      wordBits,field_length]
    omega

#print axioms child_raw_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
