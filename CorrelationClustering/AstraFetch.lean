import CorrelationClustering.AstraIndexMemory

namespace CorrelationClustering.Astra.Exec.Bits.History

/-- Decrement the cursor before issuing each request. The width test
also handles arbitrary invalid cursors supplied by a caller. -/
def backward : Driver (ℕ × Tape) := fun w st =>
  if emptyFuel w st.1 then none else
    let j := subBits w st.1 1 0
    if h : j < 2^w then some ((⟨j,h⟩,none),fun b => (j,b::st.2)) else none

theorem backward_spec (w : ℕ) (s t u : Tape) (fit : s.length < 2^w) :
    let m := contents (w := w) 0 (s ++ t)
    ideal (backward w) s.length (s.length,u) m = ((0,s ++ u),m) := by
  induction s using List.reverseRecOn generalizing t u with
  | nil => simp [ideal]
  | append_singleton s b ih =>
    simp only [List.length_append,List.length_singleton] at fit
    have low : s.length < 2^w := by omega
    have sub := subBits_spec w (s.length+1) 1 0 fit (by decide) (by omega)
    have val : contents (w := w) 0 (s ++ (b::t)) ⟨s.length,low⟩ = b := by
      simp [contents,List.getElem?_append_right]
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]
    rw [ideal]
    simp only [backward,emptyFuel_spec fit,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
      if_false,sub,add_zero,Nat.add_sub_cancel,dif_pos low,respond,val]
    exact ih (b::t) (b::u) low

def fetch (ss : List Tape) :=
  let d := massScan ss
  let z := boot ss backward d.1 (d.1,[])
  (z.1.1.2,z.2+d.2+d.1*(4*d.1.size+6))

theorem fetch_spec (ss : List Tape) :
    let d := massBits ss
    (fetch ss).1 = ss.flatten ∧ (fetch ss).2 ≤
      bootFee ss.length d d.size d + (d+ss.length*(3*d.size+1)) + d*(4*d.size+6) := by
  intro d
  have fit : d < 2^d.size := Nat.size_le.mp le_rfl
  have len : ss.flatten.length = d := by simp [d,List.length_flatten,massBits]
  obtain ⟨eq,le⟩ := massScan_spec ss fit
  obtain ⟨got,_,_,cap⟩ := boot_spec ss backward d (d,[])
  have back := backward_spec ss.flatten.length.size ss.flatten [] [] (Nat.size_le.mp le_rfl)
  simp only [List.append_nil] at back
  have res := congrArg Prod.snd got
  rw [← len,back] at res
  change (boot ss backward ss.flatten.length (ss.flatten.length,[])).1.1.2 = ss.flatten at res
  rw [len] at res
  simp only [len] at cap
  simp only [fetch,eq]
  exact ⟨res,Nat.add_le_add_right (Nat.add_le_add cap le) _⟩

#print axioms backward_spec
#print axioms fetch_spec
end CorrelationClustering.Astra.Exec.Bits.History
