import CorrelationClustering.AstraDeviceTrialValue

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive AfterBit where
  | missed | again | hit
  deriving Fintype

inductive TrialPC where
  | start | next (waiting : Bool) | flag (waiting : Bool)
  | begin (r : AfterBit) | read (r : AfterBit) (up : Bool)
  | bit (r : AfterBit) (up : Bool) | tag (r : AfterBit) (up : Bool)
  | extra (r : AfterBit) (up : Bool)
  | back (r : AfterBit) | restore (r : AfterBit) | label (r : AfterBit)
  | finish (waiting : Bool) | high | clear (empty : Bool) | skip (empty : Bool) | done
  deriving Fintype

def trialResume : AfterBit → TrialPC
  | .missed => .begin .again
  | .again => .next true
  | .hit => .next false

def trialTable : Table TrialPC
  | .start,_ => some (.next true,.push false,.stay,.stay,.stay)
  | .next w,(_,_,_,some true) => some (.flag w,.stay,.stay,.stay,.pop)
  | .flag w,(_,_,_,some b) =>
    some (.begin (if w && !b then .missed else .hit),.stay,.stay,.stay,.pop)
  | .begin r,_ => some (.read r true,.stay,.push false,.stay,.stay)
  | .read r u,(some true,_,_,_) => some (.bit r u,.pop,.stay,.stay,.stay)
  | .bit r u,(some b,_,_,_) => some (.tag r (u && b),.pop,.push (if u then !b else b),.stay,.stay)
  | .tag r u,_ => some (.read r u,.stay,.push true,.stay,.stay)
  | .read r u,(some false,_,_,_) => some (.extra r u,.stay,tickPut (!u) true,.stay,.stay)
  | .extra r u,_ => some (.back r,.stay,tickPut (!u) true,.stay,.stay)
  | .back r,(_,some true,_,_) => some (.restore r,.stay,.pop,.stay,.stay)
  | .restore r,(_,some b,_,_) => some (.label r,.push b,.pop,.stay,.stay)
  | .label r,_ => some (.back r,.push true,.stay,.stay,.stay)
  | .back r,(_,some false,_,_) => some (trialResume r,.stay,.pop,.stay,.stay)
  | .next w,(_,_,_,some false) => some (.finish w,.stay,.stay,.stay,.pop)
  | .finish _,(_,_,some false,_) => some (.clear true,.stay,.stay,.stay,.stay)
  | .finish true,(_,_,some true,_) => some (.clear false,.stay,.stay,.stay,.stay)
  | .finish false,(_,_,some true,_) => some (.high,.push true,.stay,.stay,.stay)
  | .high,_ => some (.done,.push true,.stay,.stay,.stay)
  | .clear e,(some true,_,_,_) => some (.skip e,.pop,.stay,.stay,.stay)
  | .skip e,_ => some (.clear e,.pop,.stay,.stay,.stay)
  | .clear e,(some false,_,_,_) => some (.done,(if e then .pop else .stay),.stay,.stay,.stay)
  | _,_ => none

def trialSum (up : Bool) (x : Tape) := (tickDigits (if up then .plus else .keep) x).2

theorem trial_carry (r : AfterBit) (u : Bool) (x a t z v : Tape) :
    drive trialTable (3*x.length+2) (.read r u,protect x a,t,z,v) =
      some (.back r,false::a,pushChunk (trialSum u x) t,z,v) := by
  induction x generalizing u t with
  | nil => cases u <;> rfl
  | cons b x ih =>
    have e : trialSum u (b::x) = (if u then !b else b)::trialSum (u && b) x := by
      cases u <;> cases b <;> rfl
    rw [List.length_cons,show 3*(x.length+1)+2 = 3*x.length+2+3 by omega,e,
      show (if u then !b else b)::trialSum (u && b) x =
        [if u then !b else b] ++ trialSum (u && b) x from rfl,push_chunk]
    exact ih _ (true::(if u then !b else b)::t)

theorem trial_back (r : AfterBit) (x a t z v : Tape) :
    drive trialTable (3*x.length+1) (.back r,a,protect x t,z,v) =
      some (trialResume r,pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] x a]
    exact ih _

def trialInc (j : ℕ) := 3*j.size+2+1+(3*(j+1).size+1)

theorem trial_inc (r : AfterBit) (j : ℕ) (a t z v : Tape) :
    drive trialTable (trialInc j) (.begin r,protect j.bits a,t,z,v) =
      some (trialResume r,protect (j+1).bits a,t,z,v) := by
  have g := trial_carry r true j.bits a (false::t) z v
  have e : trialSum true j.bits = (j+1).bits := congrArg Prod.snd (tick_succ j)
  rw [e,pushChunk,← tagged_protect,Nat.size_eq_bits_len] at g
  have h := trial_back r (j+1).bits.reverse (false::a) t z v
  simp only [List.length_reverse,Nat.size_eq_bits_len,pushChunk,List.reverse_reverse,
    ← tagged_protect] at h
  rw [trialInc,Nat.add_right_comm _ 1]
  exact (drive_join _ g _).trans h

#print axioms trial_carry
#print axioms trial_back
#print axioms trial_inc
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
