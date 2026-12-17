import CorrelationClustering.AstraDeviceDepthCount

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive AlignPC where
  | next | sign | neg | base | zip | read (x y : Bool) | third (d : Bool) | fourth
  | seed | more | digit | tag | blank | finish | move | put | mark
  | restore | transfer | header | countBit | done
  deriving Fintype

/-- Pair the magnitudes, padding the shorter one. Each threshold bit
    then extends both fields and is saved above the denominator tail. -/
def alignTable : Table AlignPC
  | .next,(_,some true,_,_) => some (.sign,.stay,.pop,.push true,.stay)
  | .sign,(_,some s,_,_) => some (.neg,.stay,.pop,.push true,.push s)
  | .neg,(_,some b,_,_) => some (.base,.stay,.pop,.stay,.push b)
  | .base,_ => some (.zip,.stay,.stay,.stay,.push false)
  | .zip,(some y,some x,_,_) =>
    if x || y then some (.read x y,if y then .pop else .stay,
      if x then .pop else .stay,.push true,.stay)
    else some (.seed,.pop,.pop,.stay,.stay)
  | .read x y,(a,t,_,_) => some (.third (y && a.getD false),
      if y then .pop else .stay,if x then .pop else .stay,.push true,.push (x && t.getD false))
  | .third d,_ => some (.fourth,.stay,.stay,.push d,.push true)
  | .fourth,_ => some (.zip,.stay,.stay,.push true,.stay)
  | .seed,_ => some (.more,.push false,.stay,.stay,.stay)
  | .more,(_,some true,_,_) => some (.digit,.stay,.pop,.push true,.stay)
  | .digit,(_,some b,_,_) => some (.tag,.push b,.pop,.push true,.push false)
  | .tag,_ => some (.blank,.push true,.stay,.push false,.push true)
  | .blank,_ => some (.more,.stay,.stay,.push true,.stay)
  | .more,(_,some false,_,_) => some (.finish,.stay,.pop,.push false,.push false)
  | .finish,_ => some (.move,.stay,.stay,.push true,.stay)
  | .move,(some true,_,_,_) => some (.put,.pop,.stay,.stay,.stay)
  | .put,(some b,_,_,_) => some (.mark,.pop,.stay,.stay,.push b)
  | .mark,_ => some (.move,.stay,.stay,.stay,.push true)
  | .move,(some false,_,_,_) => some (.next,.pop,.stay,.stay,.push true)
  | .next,(_,some false,_,_) => some (.restore,.stay,.pop,.stay,.stay)
  | .restore,(_,_,some true,_) => some (.transfer,.stay,.stay,.pop,.stay)
  | .transfer,(_,_,some b,_) => some (.restore,.push b,.stay,.pop,.stay)
  | .restore,(_,_,some false,_) => some (.header,.push false,.stay,.pop,.stay)
  | .header,(_,some true,_,_) => some (.countBit,.stay,.pop,.stay,.stay)
  | .countBit,(_,some b,_,_) => some (.header,.stay,.pop,.stay,.push b)
  | .header,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

theorem align_turn (x a t z v : Tape) :
    drive alignTable (3*x.length+1) (.move,protect x a,t,z,v) =
      some (.next,a,t,z,true::pushChunk x v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [show pushChunk (b::x) v = pushChunk x (true::b::v) from push_chunk [b] _ _,
      List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega]
    exact ih (true::b::v)

theorem align_extend (x a t z v : Tape) :
    let zeros := List.replicate x.length false
    drive alignTable (4*x.length+2) (.more,a,protect x t,z,v) =
      some (.move,pushChunk x a,t,true::false::pushChunk (tagged zeros) z,
        false::pushChunk zeros v) := by
  induction x generalizing a z v with
  | nil => rfl
  | cons b x ih =>
    intro zeros
    let r := List.replicate x.length false
    have e : zeros = [false] ++ r := by
      unfold zeros r
      rw [List.length_cons,List.replicate_succ]; rfl
    rw [e,show tagged ([false] ++ r) = [true,false] ++ tagged r from rfl,
      push_chunk,push_chunk,show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] _ _,
      List.length_cons,show 4*(x.length+1)+2 = 4*x.length+2+4 by omega]
    exact ih (true::b::a) (true::false::true::true::z) (true::false::v)

theorem align_zip (w p q x y : ℕ) (hw : max p q = w)
    (hx : x < 2^p) (hy : y < 2^q) (a t z v : Tape) :
    drive alignTable (4*w+2) (.zip,protect (Bits.field q y) a,protect (Bits.field p x) t,z,v) =
      some (.more,false::a,t,pushChunk (tagged (Bits.field w y)) z,pushChunk (Bits.field w x) v) := by
  induction w generalizing p q x y z v with
  | zero =>
    rw [show p = 0 by omega,show q = 0 by omega]
    rfl
  | succ w ih =>
    let b := decide (x%2 = 1)
    let d := decide (y%2 = 1)
    rw [show tagged (Bits.field (w+1) y) = [true,d] ++ tagged (Bits.field w (y/2)) by
          rw [Bits.field]; rfl,
      show Bits.field (w+1) x = [b] ++ Bits.field w (x/2) by rw [Bits.field]; rfl,
      push_chunk,push_chunk,show 4*(w+1)+2 = 4*w+2+4 by omega]
    cases p <;> cases q
    · omega
    · rename_i q
      rw [pow_zero] at hx
      rw [pow_succ] at hy
      have ex : x = 0 := by omega
      subst x
      exact ih 0 q 0 (y/2) (by omega) (by decide) (by omega)
        (true::d::true::true::z) (true::false::v)
    · rename_i p
      rw [pow_zero] at hy
      rw [pow_succ] at hx
      have ey : y = 0 := by omega
      subst y
      exact ih p 0 (x/2) 0 (by omega) (by omega) (by decide)
        (true::false::true::true::z) (true::b::v)
    · rename_i p q
      rw [pow_succ] at hx hy
      exact ih p q (x/2) (y/2) (by omega) (by omega) (by omega)
        (true::d::true::true::z) (true::b::v)

theorem align_pad (w x k : ℕ) (h : x < 2^w) :
    Bits.field (w+k) x = Bits.field w x ++ List.replicate k false := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at h
    rw [show x = 0 by omega,zero_add]
    change Bits.field k 0 = List.replicate k false
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Bits.field,List.replicate_succ]
      exact congrArg (List.cons false) ih
  | succ w ih =>
    rw [pow_succ] at h
    rw [Nat.succ_add,Bits.field,Bits.field,ih (x/2) (by omega)]
    rfl

#print axioms align_turn
#print axioms align_extend
#print axioms align_zip
#print axioms align_pad
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
