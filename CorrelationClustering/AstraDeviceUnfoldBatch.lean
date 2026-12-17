import CorrelationClustering.AstraDeviceUnfoldRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem unfold_den (d a t z v : Tape) :
    drive unfoldTable (2*d.length+1) (.den,a,t,protect d z,v) = some (.next,a,t,z,v) := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    rw [List.length_cons,show 2*(d.length+1)+1 = 2*d.length+1+2 by omega]
    exact ih

def unfoldFee (s : UnitBox.ScoreRow) :=
  8*s.1.size+4+(8*s.2.1.size+4+(2*s.2.2.size+1))+1

theorem unfold_one (s : UnitBox.ScoreRow) (a t z v : Tape) :
    drive unfoldTable (unfoldFee s) (.next,a,t,true::protect (UnitBox.scorePack s) z,v) =
      some (.next,true::protect s.1.bits a,protect s.2.1.bits t,z,v) := by
  simp only [UnitBox.scorePack,reply_pair]
  have g := unfold_field false s.1.bits (protect s.2.1.bits s.2.2.bits) a t z v
  have h := unfold_field true s.2.1.bits s.2.2.bits (true::protect s.1.bits a) t z v
  simp only [Bool.false_eq_true,ite_true,ite_false,Nat.size_eq_bits_len] at g h
  have f := unfold_den s.2.2.bits (true::protect s.1.bits a) (protect s.2.1.bits t) z v
  rw [Nat.size_eq_bits_len] at f
  exact (drive_join _ g _).trans ((drive_join _ h _).trans f)

def unfoldFeed : List UnitBox.ScoreRow → Tape → Tape
  | [],z => false::z
  | s::ss,z => true::protect (UnitBox.scorePack s) (unfoldFeed ss z)

theorem unfold_batch (ss : List UnitBox.ScoreRow) (a t z v : Tape) :
    Stops unfoldTable (.next,a,t,unfoldFeed ss z,v)
      (.done,judgeFirst (ss.map fun s => (s.1,s.2.1)) a,
        judgeSecond (ss.map fun s => (s.1,s.2.1)) t,z,v) ((ss.map unfoldFee).sum+1) := by
  induction ss generalizing a t with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    rw [List.map_cons,List.map_cons,judgeFirst,judgeSecond,unfoldFeed,List.sum_cons,Nat.add_assoc]
    constructor
    · rw [drive_join _ (unfold_one ..)]
      exact (ih _ _).1
    · exact (ih _ _).2

def unfoldInput (cs : List (Fin n)) (row : List ℚ) (jobs : List (List UnitBox.ScoreRow))
    (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false,false],tallyHeader n cs.length (UnitBox.wireRow row ++ false::u),
    unfoldFeed (jobs.map UnitBox.scoreFold) (false::false::false::z),false::v)

def unfoldWork (jobs : List (List UnitBox.ScoreRow)) :=
  ((jobs.map UnitBox.scoreFold).map unfoldFee).sum+1

theorem unfold_input (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k Z : ℕ) (row : List ℚ) (t z v : Tape) :
    let cs := gridCenters get S m u k
    let js := scoreJobs get S m u k
    Stops unfoldTable (.next,unfoldInput cs row js Z t z v)
      (.done,judgeInput cs row (gridPairs get S m u k) Z t z v) (unfoldWork js) := by
  intro cs js
  rw [← score_jobs]
  simp only [unfoldInput,judgeInput]
  have h (a b : Tape) := unfold_batch (js.map UnitBox.scoreFold) a b (false::false::false::z) (false::v)
  rw [List.map_map] at h
  exact h _ _

#print axioms unfold_den
#print axioms unfold_one
#print axioms unfold_batch
#print axioms unfold_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
