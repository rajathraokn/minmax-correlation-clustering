import CorrelationClustering.AstraDeviceTickDigits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive TickPC where
  | start (m : TickMode) | open (m : TickMode) | read (m : TickMode)
  | bit (m : TickMode) | look (m : TickMode) (b : Bool)
  | tag (m : TickMode) (d : Bool) | mid (m : TickMode) (d : Bool)
  | top (m : TickMode) (d : Bool)
  | end1 (s d : Bool) | end2 (s d : Bool) | end3 (s d : Bool) | end4 (s d : Bool)
  | sign (s : Bool) | last | back | restore | label | done
  deriving Fintype

def tickPut (skip x : Bool) : Edit := if skip then .stay else .push x

/-- The lookahead is the next framing bit. The third stack stores
    the original word so the same radius can be read again. -/
def tickTable : Table TickPC
  | .start m,_ => some (.open m,.stay,.push false,.push false,.stay)
  | .open m,_ => some (.read m,.stay,.push true,.stay,.stay)
  | .read m,(some true,_,_,_) => some (.bit m,.pop,.stay,.stay,.stay)
  | .bit m,(some x,_,_,_) => some (.look m x,.pop,.stay,.push x,.stay)
  | .look m x,(some more,_,_,_) =>
    let d := tickDrop m x more
    some (.tag (tickNext m x) d,.stay,tickPut d (tickBit m x),.push true,.stay)
  | .tag m d,_ => some (.mid m d,.stay,tickPut d true,.stay,.stay)
  | .mid m d,_ => some (.top m d,.stay,tickPut d true,.stay,.stay)
  | .top m d,_ => some (.read m,.stay,tickPut d true,.stay,.stay)
  | .read .keep,(some false,_,_,_) => some (.end1 false true,.stay,.stay,.stay,.stay)
  | .read .plus,(some false,_,_,_) => some (.end1 false false,.stay,.stay,.stay,.stay)
  | .read .minus,(some false,_,_,_) => some (.end1 true false,.stay,.stay,.stay,.stay)
  | .end1 s d,_ => some (.end2 s d,.stay,tickPut d true,.stay,.stay)
  | .end2 s d,_ => some (.end3 s d,.stay,tickPut d true,.stay,.stay)
  | .end3 s d,_ => some (.end4 s d,.stay,tickPut d true,.stay,.stay)
  | .end4 s d,_ => some (.sign s,.stay,tickPut d true,.stay,.stay)
  | .sign s,_ => some (.last,.stay,.push s,.stay,.stay)
  | .last,_ => some (.back,.stay,.push true,.stay,.stay)
  | .back,(_,_,some true,_) => some (.restore,.stay,.stay,.pop,.stay)
  | .restore,(_,_,some x,_) => some (.label,.push x,.stay,.pop,.stay)
  | .label,_ => some (.back,.push true,.stay,.stay,.stay)
  | .back,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

def tickOut (p : Bool × Tape) (t : Tape) :=
  true::p.1::(tagged (tagged p.2.reverse) ++ t)

theorem tick_end (m : TickMode) (a t z v : Tape) :
    drive tickTable 7 (.read m,false::a,t,z,v) =
      some (.back,false::a,tickOut (tickDigits m []) t,z,v) := by
  cases m <;> rfl

def tickWrite (m : TickMode) (b : Bool) (x t : Tape) :=
  if tickDrop m b (!x.isEmpty) then t else true::true::true::tickBit m b::t

theorem tick_head (m : TickMode) (b : Bool) (x a t z v : Tape) :
    drive tickTable 6 (.read m,protect (b::x) a,t,z,v) =
      some (.read (tickNext m b),protect x a,tickWrite m b x t,true::b::z,v) := by
  cases m <;> cases b <;> cases x <;> rfl

theorem tick_push (m : TickMode) (b : Bool) (x t : Tape) :
    tickOut (tickDigits m (b::x)) t =
      tickOut (tickDigits (tickNext m b) x) (tickWrite m b x t) := by
  rw [tickDigits]
  simp only [tickWrite,tickOut]
  split <;> simp [tagged,List.flatMap_append,List.append_assoc]

theorem tick_scan (m : TickMode) (x a t z v : Tape) :
    drive tickTable (6*x.length+7) (.read m,protect x a,t,z,v) =
      some (.back,false::a,tickOut (tickDigits m x) t,pushChunk x z,v) := by
  induction x generalizing m t z with
  | nil => exact tick_end m a t z v
  | cons b x ih =>
    rw [List.length_cons,show 6*(x.length+1)+7 = 6+(6*x.length+7) by omega,
      drive_join _ (tick_head ..),tick_push,show pushChunk (b::x) z =
        pushChunk x (true::b::z) from push_chunk [b] x z]
    exact ih _ _ _

#print axioms tick_end
#print axioms tick_head
#print axioms tick_push
#print axioms tick_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
