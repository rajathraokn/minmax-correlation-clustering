import CorrelationClustering.AstraDeviceDepthSign

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Expand high bits first on the first tape. The second tape holds a
    temporary unary counter above a fresh delimiter. -/
inductive FactorPC where
  | start | next | take | move (b : Bool) | back (b : Bool) | again (b : Bool)
  | copy | bit | tag | neg | sign | mark | done
  deriving Fintype

def factorTable : Table FactorPC
  | .start,(_,_,_,some true) => some (.next,.push false,.stay,.stay,.pop)
  | .start,(_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | .next,(_,_,_,some true) => some (.take,.stay,.push false,.stay,.pop)
  | .take,(_,_,_,some b) => some (.move b,.stay,.stay,.stay,.pop)
  | .move b,(some true,_,_,_) => some (.move b,.pop,.push true,.stay,.stay)
  | .move b,(some false,_,_,_) => some (.back b,.stay,.stay,.stay,.stay)
  | .back b,(_,some true,_,_) => some (.again b,.push true,.pop,.stay,.stay)
  | .again b,_ => some (.back b,.push true,.stay,.stay,.stay)
  | .back b,(_,some false,_,_) => some (.next,if b then .push true else .stay,.pop,.stay,.stay)
  | .next,(_,_,_,some false) => some (.copy,.push false,.stay,.stay,.pop)
  | .copy,(_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit,(_,_,_,some b) => some (.tag,.push b,.stay,.stay,.pop)
  | .tag,_ => some (.copy,.push true,.stay,.stay,.stay)
  | .copy,(_,_,_,some false) => some (.neg,.stay,.stay,.stay,.pop)
  | .neg,(_,_,_,some b) => some (.sign,.push b,.stay,.stay,.pop)
  | .sign,(_,_,_,some s) => some (.mark,.push s,.stay,.stay,.pop)
  | .mark,_ => some (.start,.push true,.stay,.stay,.stay)
  | _,_ => none

theorem factor_move (b : Bool) (k : ℕ) (a t z v : Tape) :
    drive factorTable (k+1) (.move b,unary k ++ false::a,t,z,v) =
      some (.back b,false::a,unary k ++ t,z,v) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ t = unary k ++ true::t by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::t)

theorem factor_back (b : Bool) (k : ℕ) (a t z v : Tape) :
    drive factorTable (2*k+1) (.back b,a,unary k ++ false::t,z,v) =
      some (.next,unary (2*k+b.toNat) ++ a,t,z,v) := by
  induction k generalizing a with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,
      show 2*(k+1)+b.toNat = 2*k+b.toNat+2 by omega,
      show unary (2*k+b.toNat+2) ++ a = unary (2*k+b.toNat) ++ (true::true::a) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::true::a)

theorem factor_step (b : Bool) (k : ℕ) (a t z v : Tape) :
    drive factorTable (3*k+4) (.next,unary k ++ false::a,t,z,true::b::v) =
      some (.next,unary (2*k+b.toNat) ++ false::a,t,z,v) := by
  rw [show 3*k+4 = (k+1+(2*k+1))+2 by omega]
  exact (drive_join _ (factor_move b k a (false::t) z v) _).trans
    (factor_back b k (false::a) t z v)

theorem factor_digits (w x : ℕ) (h : x < 2^w) (a t z v : Tape) :
    drive factorTable (digitTime w x+w) (.next,false::a,t,z,pushChunk (Bits.field w x) v) =
      some (.next,unary x ++ false::a,t,z,v) := by
  induction w generalizing x v with
  | zero =>
    rw [pow_zero] at h
    rw [show x = 0 by omega]
    rfl
  | succ w ih =>
    rw [pow_succ] at h
    let b := decide (x%2=1)
    have e : 2*(x/2)+b.toNat = x := by
      by_cases r : x%2=1 <;> simp [b,r] <;> omega
    rw [show pushChunk (Bits.field (w+1) x) v =
        pushChunk (Bits.field w (x/2)) (true::b::v) from push_chunk [b] _ _,
      digitTime,show digitTime w (x/2)+(3*(x/2)+3)+(w+1) =
        digitTime w (x/2)+w+(3*(x/2)+4) by omega,
      drive_join _ (ih (x/2) (by omega) (true::b::v))]
    simpa only [e] using factor_step b (x/2) a t z v

theorem factor_copy (x a t z v : Tape) :
    drive factorTable (3*x.length+1) (.copy,a,t,z,protect x v) =
      some (.neg,pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] x a,
      List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega]
    exact ih (true::b::a)

#print axioms factor_move
#print axioms factor_back
#print axioms factor_step
#print axioms factor_digits
#print axioms factor_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
