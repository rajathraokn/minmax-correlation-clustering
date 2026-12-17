import CorrelationClustering.AstraDeviceTemplateRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive WrapPC where
  | start | mask | read | tag | width | bit | done
  deriving Fintype

def wrapHeader : Table WrapPC
  | .start, _ => some (.mask,.push false,.stay,.stay,.stay)
  | .mask, (_,_,some true,_) => some (.read,.stay,.stay,.pop,.stay)
  | .read, (_,_,some b,_) => some (.tag,.push b,.stay,.pop,.stay)
  | .tag, _ => some (.mask,.push true,.stay,.stay,.stay)
  | .mask, _ => some (.width,.push false,.stay,.pop,.stay)
  | .width, (_,_,_,some true) => some (.bit,.push false,.stay,.stay,.pop)
  | .bit, _ => some (.width,.push true,.stay,.stay,.stay)
  | .width, _ => some (.done,.stay,.stay,.stay,.pop)
  | _, _ => none

theorem wrap_mask (x a t z v : Tape) :
    drive wrapHeader (3*x.length+1) (.mask,a,t,protect x z,v) =
      some (.width,false::pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      show b::x = [b] ++ x by rfl,push_chunk]
    exact ih (true::b::a)

#print axioms wrap_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem header_zeros (w : ℕ) (a t z v : Tape) :
    Stops wrapHeader (.width,a,t,z,unary w ++ (false::v)) (.done,tagged (blanks w) ++ a,t,z,v) (2*w+1) := by
  induction w generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ w ih =>
    rw [show 2*(w+1)+1 = 2*w+1+2 by omega,
      show blanks (w+1) = blanks w ++ [false] from List.replicate_add ..,
      tagged,List.flatMap_append,List.append_assoc]
    exact ⟨(ih (true::false::a)).1,rfl⟩

#print axioms header_zeros
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem record_header (U : Finset (Fin n)) (a t z v : Tape) :
    Stops wrapHeader (.start,a,t,protect (packedMask U) z,unary (labelWidth n) ++ (false::v))
      (.done,protect (wordBits (n := n) none) (protect (packedMask U).reverse a),t,z,v)
      (3*n+2*labelWidth n+3) := by
  have g := wrap_mask (packedMask U) (false::a) t z (unary (labelWidth n) ++ (false::v))
  rw [show (packedMask U).length = n by simp [packedMask],pushChunk,← tagged_protect] at g
  have h := header_zeros (labelWidth n) (false::protect (packedMask U).reverse a) t z v
  rw [← tagged_protect] at h
  rw [show wordBits (n := n) none = blanks (labelWidth n) from default_zero _,
    show 3*n+2*labelWidth n+3 = (3*n+1+(2*labelWidth n+1))+1 by omega]
  exact ⟨(drive_join _ g _).trans h.1,rfl⟩

#print axioms record_header
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
