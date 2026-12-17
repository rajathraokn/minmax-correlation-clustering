import CorrelationClustering.AstraDeviceParkFields

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem park_count (a t z v : Tape) :
    drive parkLeaf (2*a.length+1) (.count,a,t,z,v) =
      some (.size,[],pushChunk a t,z,unary a.length ++ v) := by
  induction a generalizing t v with
  | nil => rfl
  | cons b a ih =>
    rw [List.length_cons,show 2*(a.length+1)+1 = 2*a.length+1+2 by omega,park_cons,
      show unary (a.length+1) = unary a.length ++ [true] from List.replicate_add ..,
      List.append_assoc]
    exact ih (true::b::t) (true::v)

#print axioms park_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem park_size (a t z v : Tape) :
    Stops parkLeaf (.size,a,t,z,v) (.done,v.reverse ++ a,t,z,[]) (v.length+1) := by
  induction v generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::a)).1,rfl⟩

#print axioms park_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def parked (a t z : Tape) := protect a.reverse (protect z.reverse t)

theorem park_end (a t z : Tape) (len : a.length = n) :
    Stops parkLeaf (.zeros,a,pushChunk z (false::t),[],blanks (labelWidth n))
      (.done,unary n,parked a t z,wordBits (n := n) none,[]) (labelWidth n+1+(2*n+1+(n+1))) := by
  let w := labelWidth n
  let u := pushChunk z (false::t)
  have f := park_zeros a u [] (blanks w)
  rw [blanks,List.reverse_replicate,List.length_replicate,List.append_nil] at f
  have g := park_count a (false::u) (blanks w) []
  rw [len,List.append_nil] at g
  have h := park_size [] (pushChunk a (false::u)) (blanks w) (unary n)
  rw [unary,List.reverse_replicate,List.length_replicate,List.append_nil] at h
  rw [parked,tagged_protect,tagged_protect,
    show wordBits (n := n) none = blanks w from default_zero _]
  exact stops_after f (stops_after g h)

#print axioms park_end
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
