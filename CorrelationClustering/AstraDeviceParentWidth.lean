import CorrelationClustering.AstraDeviceDepthRecords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive ParentPC where
  | start | scanD | bitD | tagD | scanB | bitB | tagB | done
  deriving Fintype

def parentWord : Table ParentPC
  | .start,_ => some (.scanD,.stay,.stay,.push false,.stay)
  | .scanD,(_,_,_,some true) => some (.bitD,.stay,.stay,.stay,.pop)
  | .bitD,(_,_,_,some b) => some (.tagD,.stay,.stay,.push b,.pop)
  | .tagD,_ => some (.scanD,.stay,.stay,.push true,.stay)
  | .scanD,(_,_,_,some false) => some (.scanB,.stay,.stay,.stay,.pop)
  | .scanB,(_,some true,_,_) => some (.bitB,.stay,.pop,.stay,.stay)
  | .bitB,(_,some b,_,_) => some (.tagB,.stay,.pop,.push b,.stay)
  | .tagB,_ => some (.scanB,.stay,.stay,.push true,.stay)
  | .scanB,(_,some false,_,_) => some (.done,.stay,.pop,.push false,.stay)
  | _,_ => none

theorem parent_scan_d (x y a t z v : Tape) :
    drive parentWord (3*x.length+1) (.scanD,a,t,protect y z,protect x v) =
      some (.scanB,a,t,protect (x.reverse++y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem parent_scan_b (x y a t z v : Tape) :
    drive parentWord (3*x.length+1) (.scanB,a,protect x t,protect y z,v) =
      some (.done,a,t,protect [] (protect (x.reverse++y) z),v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

def parentWidth := seqTable zeroWidth parentWord (fun _ => .start)

theorem parent_width (n : ℕ) (y t p v : Tape) :
    let a := protect (unary n) []
    let d := protect p v
    let x := wordBits (n := n) none
    ∃ i ≤ 14*n+19+3*y.length, Stops parentWidth (.inl .start,a,protect y.reverse t,[],d)
      (.inr .done,a,t,protect [] (protect (y++x) []),d) i := by
  intro a d x
  obtain ⟨i,hi,h⟩ := zero_width_run n [] (protect y.reverse t) [] d
  have e : extendJob x d = protect x.reverse d := by cases p <;> rfl
  rw [e] at h
  have r := parent_scan_d x.reverse [] a (protect y.reverse t) [] d
  have s := parent_scan_b y.reverse x a t [] d
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r s
  have g : Stops parentWord (.start,a,protect y.reverse t,[],protect x.reverse d)
      (.done,a,t,protect [] (protect (y++x) []),d) (3*x.length+1+(3*y.length+1)+1) := by
    refine ⟨?_,rfl⟩
    rw [drive]
    change drive parentWord _ (.scanD,a,protect y.reverse t,protect [] [],protect x.reverse d) = _
    rw [drive_join _ r]
    exact s
  have sz : x.length ≤ n+1 := by
    rw [show x = Bits.field (n+1).size 0 from rfl, Bits.field_length]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨_,by omega,seq_stops (q := parentWord) (fun _ => .start) h g⟩

#print axioms parent_scan_d
#print axioms parent_scan_b
#print axioms parent_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
