import CorrelationClustering.AstraDeviceDepthFactor

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def turnTapes {α : Type} (third : Bool) (x : Four α) : Four α :=
  if third then (x.2.2.1,x.2.1,x.1,x.2.2.2) else (x.2.1,x.1,x.2.2.1,x.2.2.2)

def turnCfg {C : Type} (b : Bool) (x : Config C) : Config C := (x.1,turnTapes b x.2)

def turnTable {C : Type} [Fintype C] (b : Bool) (p : Table C) : Table C :=
  fun q t => (p q (turnTapes b t)).map fun r => (r.1,turnTapes b r.2)

theorem count_turn {C : Type} [Fintype C] (b : Bool) (p : Table C) (a : Config C) :
    step (turnTable b p) (turnCfg b a) = (step p a).map (turnCfg b) := by
  obtain ⟨q,x,y,z,v⟩ := a
  cases b <;> simp only [step,turnTable,turnCfg,turnTapes,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    cases e : p q (x.head?,y.head?,z.head?,v.head?) with
    | none => rfl
    | some r => obtain ⟨c,i,j,k,l⟩ := r; rfl

theorem count_redirect {C : Type} [Fintype C] {p : Table C} {a d : Config C} {i : ℕ}
    (b : Bool) (h : Stops p a d i) :
    Stops (turnTable b p) (turnCfg b a) (turnCfg b d) i := by
  refine ⟨?_,by rw [count_turn,h.2]; rfl⟩
  have g := h.1
  clear h
  induction i generalizing a with
  | zero => rw [drive] at g; cases g; rfl
  | succ i ih =>
    rw [drive,count_turn]
    rw [drive] at g
    cases e : step p a with
    | none => simp [e] at g
    | some c => rw [e] at g; exact ih g

/-- Finish the factor machine with a fixed trailer for an empty
    magnitude and two clear signs. Leave the caller suffix untouched. -/
def countFrame (bs v : Tape) := pushChunk bs (false::false::false::false::false::v)

theorem count_pad (w x : ℕ) (h : x < 2^w) (a t z v : Tape) :
    Stops factorTable (.next,false::a,t,z,countFrame (Bits.field w x) v)
      (.done,true::false::false::false::(unary x ++ false::a),t,z,v)
      (digitTime w x+w+6) := by
  have g := factor_digits w x h a t z (false::false::false::false::false::v)
  exact ⟨(drive_join _ g 6).trans rfl,rfl⟩

def countClean : Table (Bool × Bool)
  | (false,false),_ => some ((false,true),.pop,.stay,.stay,.stay)
  | (false,true),_ => some ((true,false),.pop,.stay,.stay,.stay)
  | (true,false),_ => some ((true,true),.pop,.stay,.stay,.stay)
  | _,_ => none

def countProgram := seqTable factorTable countClean (fun _ => (false,false))
def countTicks (w x : ℕ) := digitTime w x+w+6+1+3

theorem count_clean (w x : ℕ) (h : x < 2^w) (a t z v : Tape) :
    Stops countProgram (.inl .next,false::a,t,z,countFrame (Bits.field w x) v)
      (.inr (true,true),false::(unary x ++ false::a),t,z,v) (countTicks w x) := by
  have g : Stops countClean ((false,false),true::false::false::false::(unary x ++ false::a),t,z,v)
      ((true,true),false::(unary x ++ false::a),t,z,v) 3 := ⟨rfl,rfl⟩
  exact seq_stops (q := countClean) (fun _ => (false,false)) (count_pad w x h a t z v) g

theorem count_shift (c w x : ℕ) :
    Bits.field (w+c) (2^c*x) = List.replicate c false ++ Bits.field w x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.mul_right_comm (2^c) 2 x, Nat.add_succ, Bits.field,
      show 2^c*x*2%2 = 0 by omega,show 2^c*x*2/2 = 2^c*x by omega,ih,
      List.replicate_succ]
    rfl

#print axioms count_turn
#print axioms count_redirect
#print axioms count_pad
#print axioms count_clean
#print axioms count_shift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
