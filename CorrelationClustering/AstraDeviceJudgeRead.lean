import CorrelationClustering.AstraDeviceJudgeBit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive JudgePC where
  | start | next | read (p : Bool) | left (p : Bool) | right (p : Bool)
  | both (p : Bool) | tag | done
  deriving Fintype

/-- Process the low bits first. Once one input ends its higher bits are zero.
    The highest unequal column determines the final decision. -/
def judgeTable : Table JudgePC
  | .start,_ => some (.next,.stay,.stay,.stay,.push false)
  | .next,(some true,_,_,_) => some (.read true,.pop,.stay,.stay,.stay)
  | .next,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .read p,(some true,some true,_,_) => some (.both p,.pop,.pop,.stay,.stay)
  | .read p,(some true,some false,_,_) => some (.left p,.pop,.stay,.stay,.stay)
  | .read p,(some false,some true,_,_) => some (.right p,.stay,.pop,.stay,.stay)
  | .both p,(some x,some y,_,_) => some (.read (judgePick p x y),.pop,.pop,.stay,.stay)
  | .left p,(some x,_,_,_) => some (.read (judgePick p x false),.pop,.stay,.stay,.stay)
  | .right p,(_,some y,_,_) => some (.read (judgePick p false y),.stay,.pop,.stay,.stay)
  | .read p,(some false,some false,_,_) => some (.tag,.pop,.pop,.stay,.push p)
  | .tag,_ => some (.next,.stay,.stay,.stay,.push true)
  | _,_ => none

theorem judge_read (p : Bool) (x y a t z v : Tape) :
    drive judgeTable (2*max x.length y.length+2) (.read p,protect x a,protect y t,z,v) =
      some (.next,a,t,z,true::judgeResult p (UnitBox.wireNat x) (UnitBox.wireNat y)::v) := by
  induction x generalizing y p with
  | nil =>
    induction y generalizing p with
    | nil =>
      rw [show judgeResult p (UnitBox.wireNat []) (UnitBox.wireNat []) = p by
        simp [judgeResult]]
      rfl
    | cons b y ih =>
      rw [List.length_cons,show 2*max ([] : Tape).length (y.length+1)+2 =
        2*max ([] : Tape).length y.length+2+2 by simp; omega,
        UnitBox.wireNat,UnitBox.wireNat,judge_right]
      exact ih _
  | cons b x ih =>
    cases y with
    | nil =>
      rw [List.length_cons,show 2*max (x.length+1) ([] : Tape).length+2 =
        2*max x.length ([] : Tape).length+2+2 by simp; omega,
        UnitBox.wireNat,UnitBox.wireNat,judge_left]
      exact ih _ []
    | cons c y =>
      rw [List.length_cons,List.length_cons,show 2*max (x.length+1) (y.length+1)+2 =
        2*max x.length y.length+2+2 by omega,UnitBox.wireNat,UnitBox.wireNat,judge_bit]
      exact ih _ y

abbrev JudgePair := ℕ × ℕ
def judgeFee (q : JudgePair) := 2*max q.1.size q.2.size+2+1
def judgeBool (q : JudgePair) := decide (q.1 ≤ q.2)

theorem judge_one (q : JudgePair) (a t z v : Tape) :
    drive judgeTable (judgeFee q) (.next,true::protect q.1.bits a,protect q.2.bits t,z,v) =
      some (.next,a,t,z,true::judgeBool q::v) := by
  have g := judge_read true q.1.bits q.2.bits a t z v
  rw [UnitBox.wire_nat,UnitBox.wire_nat,judge_equal,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at g
  exact g

#print axioms judge_read
#print axioms judge_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
