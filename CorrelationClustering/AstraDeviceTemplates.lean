import CorrelationClustering.AstraDeviceDefaultBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive TemplatePC where
  | start | stopBit | lead | leadTag | rest | tag | load | move | store | endTag | pass | flag | done
  deriving Fintype

/-- Finish the identity suffix with the zero-vertex label, then prepare
the absent-label suffix and save the width for the record header. -/
def templates : Table TemplatePC
  | .start, _ => some (.stopBit,.stay,.push false,.stay,.stay)
  | .stopBit, _ => some (.lead,.stay,.push true,.stay,.stay)
  | .lead, _ => some (.leadTag,.push true,.push true,.pop,.stay)
  | .leadTag, _ => some (.rest,.stay,.push true,.stay,.stay)
  | .rest, (_,_,some _,_) => some (.tag,.push true,.push false,.pop,.stay)
  | .tag, _ => some (.rest,.stay,.push true,.stay,.stay)
  | .rest, _ => some (.load,.stay,.push false,.stay,.stay)
  | .load, (_,_,_,some true) => some (.move,.stay,.stay,.stay,.pop)
  | .move, (_,_,_,some b) => some (.load,.stay,.stay,.push b,.pop)
  | .load, _ => some (.store,.stay,.stay,.stay,.pop)
  | .store, _ => some (.endTag,.stay,.push false,.stay,.push false)
  | .endTag, _ => some (.pass,.stay,.push true,.stay,.stay)
  | .pass, (some true,_,_,_) => some (.flag,.pop,.push false,.stay,.push true)
  | .flag, _ => some (.pass,.stay,.push true,.stay,.stay)
  | .pass, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem template_rest (w : ℕ) (a t v : Tape) :
    drive templates (2*w+1) (.rest,a,t,blanks w,v) =
      some (.load,unary w ++ a,false::pushChunk (blanks w) t,[],v) := by
  induction w generalizing a t with
  | zero => rfl
  | succ w ih =>
    rw [show 2*(w+1)+1 = 2*w+1+2 by omega,
      show unary (w+1) ++ a = unary w ++ (true::a) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl,
      show blanks (w+1) = [false] ++ blanks w from List.replicate_succ ..,push_chunk]
    exact ih (true::a) (true::false::t)

#print axioms template_rest
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem template_load (x a t z v : Tape) :
    drive templates (2*x.length+3) (.load,a,t,z,protect x v) =
      some (.pass,a,true::false::t,x.reverse ++ z,false::v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+3 = 2*x.length+3+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::z)

#print axioms template_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem template_pass (w : ℕ) (t z v : Tape) :
    Stops templates (.pass,unary w,t,z,v) (.done,[],pushChunk (blanks w) t,z,unary w ++ v) (2*w+1) := by
  induction w generalizing t v with
  | zero => exact ⟨rfl,rfl⟩
  | succ w ih =>
    rw [show 2*(w+1)+1 = 2*w+1+2 by omega,
      show unary (w+1) ++ v = unary w ++ (true::v) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl,
      show blanks (w+1) = [false] ++ blanks w from List.replicate_succ ..,push_chunk]
    exact ⟨(ih (true::false::t) (true::v)).1,rfl⟩

#print axioms template_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
