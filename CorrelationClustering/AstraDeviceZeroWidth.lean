import CorrelationClustering.AstraDeviceDepthFed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Claude Code Opus 5.5 xhigh supplied the halving algorithm and loop proofs. Codex adapted them to protected input, optional output and exact Device steps. -/

inductive ZeroWidthPC where
  | start | extra | copy | skip | restore | mark | test
  | tag | first | second | back | done
  deriving Fintype

def zeroWidth : Table ZeroWidthPC
  | .start,(_,_,_,some _) => some (.extra,.stay,.push false,.push false,.push false)
  | .extra,_ => some (.copy,.stay,.push true,.stay,.stay)
  | .copy,(some true,_,_,_) => some (.skip,.pop,.push true,.push true,.stay)
  | .skip,_ => some (.copy,.pop,.stay,.stay,.stay)
  | .copy,(some false,_,_,_) => some (.restore,.stay,.stay,.stay,.stay)
  | .restore,(_,_,some true,_) => some (.mark,.push true,.stay,.pop,.stay)
  | .mark,_ => some (.restore,.push true,.stay,.stay,.stay)
  | .restore,(_,_,some false,_) => some (.test,.stay,.stay,.stay,.stay)
  | .test,(_,some true,_,_) => some (.tag,.stay,.stay,.stay,.push false)
  | .tag,_ => some (.first,.stay,.stay,.stay,.push true)
  | .first,(_,some true,_,_) => some (.second,.stay,.pop,.stay,.stay)
  | .second,(_,some true,_,_) => some (.first,.stay,.pop,.push true,.stay)
  | .first,(_,some false,_,_) | .second,(_,some false,_,_) =>
    some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,some true,_) => some (.back,.stay,.push true,.pop,.stay)
  | .back,(_,_,some false,_) => some (.test,.stay,.stay,.stay,.stay)
  | .test,(_,some false,_,_) => some (.done,.stay,.pop,.pop,.stay)
  | .start,(_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _,_ => none

theorem zero_width_copy (n : ℕ) (a t z v : Tape) :
    drive zeroWidth (2*n+1) (.copy,protect (unary n) a,t,z,v) =
      some (.restore,false::a,unary n++t,unary n++z,v) := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    rw [halves_unary_snoc n t,halves_unary_snoc n z,
      show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    exact ih (true::t) (true::z)

theorem zero_width_restore (n m : ℕ) (a t z v : Tape) :
    drive zeroWidth (2*n+1) (.restore,protect (unary m) a,t,unary n++false::z,v) =
      some (.test,protect (unary (m+n)) a,t,false::z,v) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega,show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    exact ih (m+1)

theorem zero_width_half (j i : ℕ) (a t z v : Tape) :
    drive zeroWidth (j+1) (.first,a,unary j++false::t,unary i++false::z,v) =
      some (.back,a,false::t,unary (i+j/2)++false::z,v) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => rfl
  | one => rfl
  | more j ih _ =>
    rw [show i+(j+2)/2 = i+1+j/2 by omega]
    exact ih (i+1)

theorem zero_width_back (j : ℕ) (a t z v : Tape) :
    drive zeroWidth (j+1) (.back,a,t,unary j++false::z,v) =
      some (.test,a,unary j++t,false::z,v) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [halves_unary_snoc j t]
    exact ih (true::t)

theorem zero_width_loop (j m : ℕ) (a t z v : Tape) :
    ∃ i ≤ 7*j+1, Stops zeroWidth (.test,a,unary j++false::t,false::z,protect (blanks m) v)
      (.done,a,t,z,protect (blanks (m+j.size)) v) i := by
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
    cases j with
    | zero => rw [Nat.size_zero]; exact ⟨1,by omega,rfl,rfl⟩
    | succ j =>
      obtain ⟨i,hi,h⟩ := ih ((j+1)/2) (by omega) (m+1)
      have s : drive zeroWidth 2 (.test,a,unary (j+1)++false::t,false::z,protect (blanks m) v) =
          some (.first,a,unary (j+1)++false::t,unary 0++false::z,protect (blanks (m+1)) v) := rfl
      have g := zero_width_half (j+1) 0 a t z (protect (blanks (m+1)) v)
      rw [Nat.zero_add] at g
      rw [show m+(j+1).size = m+1+((j+1)/2).size by rw [size_half (j+1) (by omega)]; omega]
      exact ⟨2+(j+1+1+((j+1)/2+1+i)),by omega,
        stops_after s (stops_after g (stops_after (zero_width_back _ _ _ _ _) h))⟩

theorem zero_width_run (n : ℕ) (a t z v : Tape) :
    ∃ i ≤ 11*n+12, Stops zeroWidth (.start,protect (unary n) a,t,z,v)
      (.done,protect (unary n) a,t,z,extendJob (wordBits (n := n) none) v) i := by
  cases v with
  | nil => exact ⟨1,by omega,rfl,rfl⟩
  | cons b v =>
    have h : drive zeroWidth 2 (.start,protect (unary n) a,t,z,b::v) =
        some (.copy,protect (unary n) a,true::false::t,false::z,protect (blanks 0) (b::v)) := rfl
    have g := zero_width_copy n a (true::false::t) (false::z) (protect (blanks 0) (b::v))
    rw [← halves_unary_snoc] at g
    have r := zero_width_restore n 0 a (unary (n+1)++false::t) z (protect (blanks 0) (b::v))
    rw [Nat.zero_add] at r
    obtain ⟨i,hi,loop⟩ := zero_width_loop (n+1) 0 (protect (unary n) a) t z (b::v)
    rw [Nat.zero_add] at loop
    have e : (wordBits (n := n) none).reverse = blanks (n+1).size := by
      change (Bits.field (n+1).size 0).reverse = _
      rw [default_zero,blanks,List.reverse_replicate]
    simp only [extendJob,conditionalFrame,e,List.head?_cons,Option.isSome_some,if_true]
    exact ⟨2+(2*n+1+(2*n+1+i)),by omega,
      stops_after h (stops_after g (stops_after r loop))⟩

#print axioms zero_width_copy
#print axioms zero_width_restore
#print axioms zero_width_half
#print axioms zero_width_back
#print axioms zero_width_loop
#print axioms zero_width_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
