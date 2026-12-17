import CorrelationClustering.AstraBoxWire
import CorrelationClustering.AstraDeviceDepthAlign

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reply_bits (k : ℕ) : Bits.field k.size k = k.bits := by
  have eq (x : Tape) : residueValue x = UnitBox.wireNat x := by
    induction x with
    | nil => rfl
    | cons b x ih => rw [residueValue,UnitBox.wireNat,ih]
  have h := residue_digits k.bits
  rwa [eq,UnitBox.wire_nat,Nat.size_eq_bits_len] at h

theorem reply_pair (x t : Tape) : UnitBox.wirePair x t = protect x t := by
  rw [tagged_protect,UnitBox.wirePair,List.append_assoc]
  rfl

/-- The outer word frame surrounds a pair whose first component
    is itself framed. A denominator has only the outer framing. -/
inductive ReplyPC where
  | next | lead | sign | sTag | openNum | inner | label | neg | negTag
  | num | flag | numLead | read | tag | endNum
  | den | denLead | denRead | denTag | endDen
  | mag | magLead | magRead | magTag | endMag
  | finish | back | upper | restore | lower | done
  deriving Fintype

def replyTable : Table ReplyPC
  | .next,(_,some true,_,_) => some (.lead,.push true,.pop,.stay,.stay)
  | .lead,_ => some (.sign,.push true,.stay,.stay,.stay)
  | .sign,(_,_,_,some s) => some (.sTag,.push s,.stay,.stay,.pop)
  | .sTag,_ => some (.openNum,.push true,.stay,.stay,.stay)
  | .openNum,(_,some true,_,_) => some (.inner,.stay,.pop,.stay,.stay)
  | .inner,(_,some true,_,_) => some (.label,.stay,.pop,.stay,.stay)
  | .label,(_,some true,_,_) => some (.neg,.stay,.pop,.stay,.stay)
  | .neg,(_,some b,_,_) => some (.negTag,.push b,.pop,.stay,.stay)
  | .negTag,_ => some (.num,.push true,.stay,.stay,.stay)
  | .num,(_,some true,_,_) => some (.flag,.stay,.pop,.stay,.stay)
  | .flag,(_,some true,_,_) => some (.numLead,.push true,.pop,.stay,.stay)
  | .numLead,(_,some true,_,_) => some (.read,.push true,.pop,.stay,.stay)
  | .read,(_,some b,_,_) => some (.tag,.push b,.pop,.stay,.stay)
  | .tag,_ => some (.num,.push true,.stay,.stay,.stay)
  | .flag,(_,some false,_,_) => some (.endNum,.push false,.pop,.stay,.stay)
  | .endNum,_ => some (.den,.push true,.stay,.stay,.stay)
  | .den,(_,some true,_,_) => some (.denLead,.stay,.pop,.push true,.stay)
  | .denLead,_ => some (.denRead,.stay,.stay,.push true,.stay)
  | .denRead,(_,some b,_,_) => some (.denTag,.stay,.pop,.push b,.stay)
  | .denTag,_ => some (.den,.stay,.stay,.push true,.stay)
  | .den,(_,some false,_,_) => some (.endDen,.stay,.pop,.push false,.stay)
  | .endDen,_ => some (.mag,.stay,.stay,.push true,.stay)
  | .mag,(_,_,_,some true) => some (.magLead,.push true,.stay,.stay,.pop)
  | .magLead,_ => some (.magRead,.push true,.stay,.stay,.stay)
  | .magRead,(_,_,_,some b) => some (.magTag,.push b,.stay,.stay,.pop)
  | .magTag,_ => some (.mag,.push true,.stay,.stay,.stay)
  | .mag,(_,_,_,some false) => some (.endMag,.push false,.stay,.stay,.pop)
  | .endMag,_ => some (.next,.push true,.stay,.stay,.stay)
  | .next,(_,some false,_,_) => some (.finish,.push false,.pop,.stay,.stay)
  | .finish,_ => some (.back,.push true,.stay,.stay,.stay)
  | .back,(some true,_,_,_) => some (.upper,.pop,.stay,.stay,.stay)
  | .upper,(some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | .back,(some false,_,_,_) => some (.restore,.pop,.stay,.stay,.stay)
  | .restore,(_,_,some true,_) => some (.lower,.stay,.stay,.pop,.stay)
  | .lower,(_,_,some b,_) => some (.restore,.push b,.stay,.pop,.stay)
  | .restore,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

theorem reply_num (x y a t z v : Tape) :
    drive replyTable (5*x.length+3) (.num,a,protect (protect x y) t,z,v) =
      some (.den,pushChunk (protect x []) a,protect y t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [show protect (b::x) [] = [true,b] ++ protect x [] from rfl,push_chunk,
      List.length_cons,show 5*(x.length+1)+3 = 5*x.length+3+5 by omega]
    exact ih (true::b::true::true::a)

theorem reply_den (y a t z v : Tape) :
    drive replyTable (4*y.length+2) (.den,a,protect y t,z,v) =
      some (.mag,a,t,pushChunk (protect y []) z,v) := by
  induction y generalizing z with
  | nil => rfl
  | cons b y ih =>
    rw [show protect (b::y) [] = [true,b] ++ protect y [] from rfl,push_chunk,
      List.length_cons,show 4*(y.length+1)+2 = 4*y.length+2+4 by omega]
    exact ih (true::b::true::true::z)

theorem reply_mag (x a t z v : Tape) :
    drive replyTable (4*x.length+2) (.mag,a,t,z,protect x v) =
      some (.next,pushChunk (protect x []) a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [show protect (b::x) [] = [true,b] ++ protect x [] from rfl,push_chunk,
      List.length_cons,show 4*(x.length+1)+2 = 4*x.length+2+4 by omega]
    exact ih (true::b::true::true::a)

#print axioms reply_bits
#print axioms reply_pair
#print axioms reply_num
#print axioms reply_den
#print axioms reply_mag
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
