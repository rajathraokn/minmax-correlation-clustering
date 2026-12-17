import CorrelationClustering.AstraDeviceParkScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def widthTag (w : ℕ) := unary (2*w) ++ [false]

theorem park_width (w : ℕ) (a t z v : Tape) :
    drive parkLeaf (4*w+2) (.scan .width,a,t,widthTag w ++ z,v) =
      some (.scan .rest,a,pushChunk (widthTag w) t,z,blanks w ++ v) := by
  induction w generalizing t v with
  | zero => rfl
  | succ w ih =>
    have e : widthTag (w+1) = true::true::widthTag w := by
      rw [widthTag,widthTag,Nat.mul_succ]
      rfl
    rw [e,park_cons,park_cons,show 4*(w+1)+2 = 4*w+2+4 by omega,
      show blanks (w+1) = blanks w ++ [false] from List.replicate_add ..,List.append_assoc]
    exact ih (true::true::true::true::t) (false::v)

#print axioms park_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem park_rest (a t z v : Tape) :
    drive parkLeaf (2*z.length+1) (.scan .rest,a,t,z,v) =
      some (.zeros,a,pushChunk z t,[],v) := by
  induction z generalizing t with
  | nil => rfl
  | cons b z ih =>
    rw [List.length_cons,show 2*(z.length+1)+1 = 2*z.length+1+2 by omega,park_cons]
    exact ih (true::b::t)

#print axioms park_rest
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem park_zeros (a t z v : Tape) :
    drive parkLeaf (v.length+1) (.zeros,a,t,z,v) =
      some (.count,a,false::t,v.reverse ++ z,[]) := by
  induction v generalizing z with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ih (b::z)

#print axioms park_zeros
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
