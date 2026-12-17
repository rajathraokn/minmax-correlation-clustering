import CorrelationClustering.AstraDeviceSerialMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Use the width already computed by halves for both the dictionary
   and the counter. No width or initial register is supplied externally. -/
inductive SerialSeedPC where
  | start | load | endMask | endWord | frame | tag | restore | done
  deriving Fintype

def seedWidth : Table SerialSeedPC
  | .start,_ => some (.load,.push false,.stay,.stay,.push false)
  | .load,(_,_,some false,_) => some (.load,.push true,.stay,.pop,.push true)
  | .load,(_,_,some true,_) => some (.endMask,.stay,.stay,.pop,.stay)
  | .endMask,_ => some (.endWord,.stay,.stay,.push false,.stay)
  | .endWord,_ => some (.frame,.stay,.stay,.push false,.stay)
  | .frame,(_,_,_,some true) => some (.tag,.stay,.stay,.push false,.pop)
  | .tag,_ => some (.frame,.stay,.stay,.push true,.stay)
  | .frame,(_,_,_,some false) => some (.restore,.stay,.stay,.push true,.pop)
  | .restore,(some true,_,_,_) => some (.restore,.pop,.stay,.push false,.stay)
  | .restore,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | _,_ => none

theorem seed_load (w : ℕ) (a t z v : Tape) :
    drive seedWidth (w+1) (.load,a,t,blanks w ++ true::z,v) =
      some (.endMask,unary w ++ a,t,z,unary w ++ v) := by
  induction w generalizing a v with
  | zero => rfl
  | succ w ih =>
    rw [show unary (w+1) = unary w ++ [true] from List.replicate_add ..]
    simp only [List.append_assoc,List.singleton_append]
    exact ih (true::a) (true::v)

theorem seed_frame (w i : ℕ) (a t z v : Tape) :
    drive seedWidth (2*w+1)
      (.frame,a,t,protect (blanks i) z,unary w ++ false::v) =
      some (.restore,a,t,true::protect (blanks (i+w)) z,v) := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [show 2*(w+1)+1 = 2*w+1+1+1 by omega,show i+(w+1) = i+1+w by omega]
    exact ih (i+1)

theorem seed_restore (w : ℕ) (a t z v : Tape) :
    drive seedWidth (w+1) (.restore,unary w ++ false::a,t,z,v) =
      some (.done,a,t,blanks w ++ z,v) := by
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    rw [show blanks (w+1) = blanks w ++ [false] from List.replicate_add ..,
      List.append_assoc,List.singleton_append]
    exact ih (false::z)

theorem seed_width (n : ℕ) (a t z v : Tape) :
    let w := labelWidth n
    Stops seedWidth (.start,a,t,blanks w ++ true::z,v)
      (.done,a,t,blanks w ++ true::serialSeed n z,v) (4*w+6) := by
  intro w
  have g := seed_load w (false::a) t z (false::v)
  have f := seed_frame w 0 (unary w ++ false::a) t (false::z) v
  rw [zero_add] at f
  have h := seed_restore w a t (true::protect (blanks w) (false::z)) v
  refine ⟨?_,rfl⟩
  rw [serialSeed,default_zero,show 4*w+6 = w+1+(2*w+1+(w+1)+1+1)+1 by omega]
  exact (drive_join seedWidth g _).trans ((drive_join seedWidth f _).trans h)

def serialBook := seqTable halves (seqTable seedWidth buildBook (fun _ => .start))
  (fun _ => .inl .start)

theorem serial_book (cs : List (Fin n)) (a t z v : Tape) :
    ∃ i ≤ 12*(n+2)+1+(4*labelWidth n+6+1+bookTime n cs.length),
      Stops serialBook (.inl .start,bookInput cs a t z v)
        (.inr (.inr .done),a,pickBook (centerBook cs) ++ false::t,serialSeed n z,v) i := by
  let u := writtenIds cs (false::a)
  obtain ⟨i,hi,h⟩ := halves_correct n u t (true::z) v
  have g := seq_stops (q := buildBook) (fun _ => .start)
    (seed_width n u t z v) (build_book cs a t (serialSeed n z) v)
  have run := seq_stops (q := seqTable seedWidth buildBook (fun _ => .start))
    (fun _ => .inl .start) h g
  exact ⟨_,by omega,run⟩

#print axioms seed_load
#print axioms seed_frame
#print axioms seed_restore
#print axioms seed_width
#print axioms serial_book
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
