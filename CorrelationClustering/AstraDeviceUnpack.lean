import CorrelationClustering.AstraDeviceQueryEntry

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive Wash where
  | erase | mask | copy | word | bit | back | done
  deriving Fintype

abbrev WashPC := Bool × Wash

/-- Clean the other stacks in parallel. Keep the child key only on the
active branch. Its payload is reversed twice and the label only once. -/
def wash : Table WashPC
  | (f,.erase), (_,none,none,none) => some ((f,.mask),.stay,.stay,.stay,.stay)
  | (f,.erase), _ => some ((f,.erase),.stay,.pop,.pop,.pop)
  | (f,.mask), (some true,_,_,_) => some ((f,.copy),.pop,.stay,.stay,.stay)
  | (f,.mask), _ => some ((f,.word),.pop,.stay,.stay,.stay)
  | (f,.copy), (some b,_,_,_) => some ((f,.mask),.pop,if f then .push b else .stay,.stay,.stay)
  | (f,.word), (some true,_,_,_) => some ((f,.bit),.pop,.stay,.stay,.stay)
  | (f,.word), _ => some ((f,.back),.pop,.stay,.stay,.stay)
  | (f,.bit), (some b,_,_,_) => some ((f,.word),.pop,.stay,.push b,.stay)
  | (f,.back), (_,some b,_,_) => some ((f,.back),.push b,.pop,.stay,.stay)
  | (f,.back), _ => some ((f,.done),.stay,.stay,.stay,.stay)
  | _, _ => none

theorem wash_erase (f : Bool) (x y z v : Tape) :
    ∃ k ≤ y.length+z.length+v.length+1,
      drive wash k ((f,.erase),x,y,z,v) = some ((f,.mask),x,[],[],[]) := by
  suffices ∀ n : ℕ, y.length+z.length+v.length = n →
      ∃ k ≤ n+1, drive wash k ((f,.erase),x,y,z,v) = some ((f,.mask),x,[],[],[]) from
    this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing y z v with
  | h n ih =>
    intro len
    by_cases h : n = 0
    · simp [h] at len
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := len
      exact ⟨1,by omega,rfl⟩
    have lt : y.tail.length+z.tail.length+v.tail.length < n := by
      simp only [List.length_tail]
      omega
    obtain ⟨k,b,e⟩ := ih _ lt y.tail z.tail v.tail rfl
    refine ⟨k+1,by omega,?_⟩
    have hop : step wash ((f,.erase),x,y,z,v) =
        some ((f,.erase),x,y.tail,z.tail,v.tail) := by
      cases y <;> cases z <;> cases v <;> first | rfl | simp_all
    rw [drive,hop,Option.some_bind]
    exact e

#print axioms wash_erase
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem wash_key (f : Bool) (x y t : Tape) :
    drive wash (2*x.length+1) ((f,.mask),protect x t,y,[],[]) =
      some ((f,.word),t,(if f then x.reverse ++ y else y),[],[]) := by
  induction x generalizing y with
  | nil => cases f <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases f
    · exact ih y
    · exact ih (b::y)

#print axioms wash_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem wash_word (f : Bool) (x y z : Tape) :
    drive wash (2*x.length+1) ((f,.word),protect x [],y,z,[]) =
      some ((f,.back),[],y,x.reverse ++ z,[]) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::z)

#print axioms wash_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem wash_back (f : Bool) (x y z : Tape) :
    Stops wash ((f,.back),x,y,z,[]) ((f,.done),y.reverse ++ x,[],z,[]) (y.length+1) := by
  induction y generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b y ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::x)).1,rfl⟩

#print axioms wash_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
