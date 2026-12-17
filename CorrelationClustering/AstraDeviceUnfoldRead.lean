import CorrelationClustering.AstraDeviceScoreJobs

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive UnfoldPC where
  | next | begin (r : Bool) | read (r : Bool) | lead (r : Bool) | label (r : Bool)
  | bit (r : Bool) | tag (r : Bool) | back (r : Bool) | copy (r : Bool)
  | again (r : Bool) | den | skip | done
  deriving Fintype

/-- Each TM2 result consists of two framed numerators and a raw
    denominator, all enclosed in one outer word. -/
def unfoldTable : Table UnfoldPC
  | .next,(_,_,some true,_) => some (.begin false,.stay,.stay,.pop,.stay)
  | .next,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | .begin false,_ => some (.read false,.push false,.stay,.stay,.push false)
  | .begin true,_ => some (.read true,.stay,.push false,.stay,.push false)
  | .read r,(_,_,some true,_) => some (.lead r,.stay,.stay,.pop,.stay)
  | .lead r,(_,_,some true,_) => some (.label r,.stay,.stay,.pop,.stay)
  | .lead r,(_,_,some false,_) => some (.back r,.stay,.stay,.pop,.stay)
  | .label r,(_,_,some true,_) => some (.bit r,.stay,.stay,.pop,.stay)
  | .bit r,(_,_,some b,_) => some (.tag r,.stay,.stay,.pop,.push b)
  | .tag r,_ => some (.read r,.stay,.stay,.stay,.push true)
  | .back r,(_,_,_,some true) => some (.copy r,.stay,.stay,.stay,.pop)
  | .copy false,(_,_,_,some b) => some (.again false,.push b,.stay,.stay,.pop)
  | .copy true,(_,_,_,some b) => some (.again true,.stay,.push b,.stay,.pop)
  | .again false,_ => some (.back false,.push true,.stay,.stay,.stay)
  | .again true,_ => some (.back true,.stay,.push true,.stay,.stay)
  | .back false,(_,_,_,some false) => some (.begin true,.push true,.stay,.stay,.pop)
  | .back true,(_,_,_,some false) => some (.den,.stay,.stay,.stay,.pop)
  | .den,(_,_,some true,_) => some (.skip,.stay,.stay,.pop,.stay)
  | .skip,_ => some (.den,.stay,.stay,.pop,.stay)
  | .den,(_,_,some false,_) => some (.next,.stay,.stay,.pop,.stay)
  | _,_ => none

theorem unfold_read (r : Bool) (x y a t z v : Tape) :
    drive unfoldTable (5*x.length+2) (.read r,a,t,protect (protect x y) z,v) =
      some (.back r,a,t,protect y z,pushChunk x v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 5*(x.length+1)+2 = 5*x.length+2+5 by omega,
      show pushChunk (b::x) v = pushChunk x (true::b::v) from push_chunk [b] x v]
    exact ih _

theorem unfold_back (r : Bool) (x a t z v : Tape) :
    drive unfoldTable (3*x.length+1) (.back r,a,t,z,protect x v) =
      some (if r then (UnfoldPC.den,a,pushChunk x t,z,v)
        else (UnfoldPC.begin true,true::pushChunk x a,t,z,v)) := by
  induction x generalizing a t with
  | nil => cases r <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      show pushChunk (b::x) t = pushChunk x (true::b::t) from push_chunk [b] x t,
      show pushChunk (b::x) a = pushChunk x (true::b::a) from push_chunk [b] x a]
    cases r
    · exact ih (true::b::a) t
    · exact ih a (true::b::t)

theorem unfold_field (r : Bool) (x y a t z v : Tape) :
    drive unfoldTable (8*x.length+4) (.begin r,a,t,protect (protect x y) z,v) =
      some (if r then (UnfoldPC.den,a,protect x t,protect y z,v)
        else (UnfoldPC.begin true,true::protect x a,t,protect y z,v)) := by
  have g (i j : Tape) := unfold_read r x y i j z (false::v)
  simp only [pushChunk,← tagged_protect] at g
  have h (i j : Tape) := unfold_back r x.reverse i j (protect y z) v
  simp only [List.length_reverse,pushChunk,List.reverse_reverse] at h
  rw [show 8*x.length+4 = 5*x.length+2+(3*x.length+1)+1 by omega,
    tagged_protect x t,tagged_protect x a]
  cases r
  · exact (drive_join _ (g (false::a) t) _).trans (h (false::a) t)
  · exact (drive_join _ (g a (false::t)) _).trans (h a (false::t))

#print axioms unfold_read
#print axioms unfold_back
#print axioms unfold_field
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
