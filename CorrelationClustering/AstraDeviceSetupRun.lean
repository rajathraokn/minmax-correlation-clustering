import CorrelationClustering.AstraDeviceSeekSetup

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def setupTime (n : ℕ) (z : Tape) := n+3*labelWidth n+4*z.length+5

theorem setup_run (n : ℕ) (t z : Tape) :
    Stops keySetup (.count,[],t,unary n ++ (false::heavyWidth n z),[])
      (.done,unary n,t,wordBits (n := n) none,z) (setupTime n z) := by
  let w := labelWidth n
  have a := setup_count n [] t (heavyWidth n z) []
  rw [List.append_nil] at a
  have b := setup_width w (false::unary n) t z []
  rw [List.append_nil] at b
  have c := setup_store z (false::unary n) t (blanks w)
  rw [pass_bits] at c
  have d := setup_zeros w (protect z.reverse (unary n)) t []
  rw [List.append_nil] at d
  have e := setup_back z.reverse (unary n) t (blanks w) []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at e
  rw [show setupTime n z = n+1+(2*w+1+(2*z.length+1+(w+1+(2*z.length+1)))) by
    unfold setupTime w; omega,show wordBits (n := n) none = blanks w from default_zero _]
  exact stops_after a (stops_after b (stops_after c (stops_after d e)))

#print axioms setup_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def saveCaller : Table Bool
  | false, (_,_,_,some b) => some (false,.stay,.stay,.push b,.pop)
  | false, _ => some (true,.stay,.stay,.stay,.stay)
  | true, _ => none

theorem seek_save (a t z v : Tape) :
    Stops saveCaller (false,a,t,z,v) (true,a,t,v.reverse ++ z,[]) (v.length+1) := by
  induction v generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::z)).1,rfl⟩

#print axioms seek_save
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
