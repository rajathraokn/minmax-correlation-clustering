import CorrelationClustering.AstraDeviceAlignRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem align_restore (x a t z v : Tape) :
    drive alignTable (2*x.length+1) (.restore,a,t,protect x z,v) =
      some (.header,false::(x.reverse ++ a),t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::a)

theorem align_header (x a t z v : Tape) :
    drive alignTable (2*x.length+1) (.header,a,protect x t,z,v) =
      some (.done,a,t,z,x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::v)

theorem align_body (qs : List RadiusQuery) : alignBody qs ++ [false] = signDens qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show alignBody (q::qs) = alignWord q ++ alignBody qs from rfl,
      List.append_assoc,ih,alignWord,List.cons_append,signDens,tagged_protect,tagged_protect]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem align_block (n Z : ℕ) (v : Tape) :
    countBlock n Z [] ++ v = countBlock n Z v := by
  simp only [countBlock,countFrame,pushChunk,List.append_assoc,List.cons_append,List.nil_append]

#print axioms align_restore
#print axioms align_header
#print axioms align_body
#print axioms align_block
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
