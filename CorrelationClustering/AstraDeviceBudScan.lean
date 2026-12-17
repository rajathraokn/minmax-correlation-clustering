import CorrelationClustering.AstraDeviceTwigNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem bud_prefix (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ)
    (acc : List (ℕ × Tape)) (h : ∀ t ∈ acc, t.1 < n ∧ t.2.length = n) :
    let a := twigRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,acc)
    a.1.length = n ∧ a.2.length ≤ acc.length + j*n ∧ ∀ t ∈ a.2, t.1 < n ∧ t.2.length = n := by
  induction j generalizing T acc with
  | zero => simpa [twigRounds,packedMask] using h
  | succ j ih =>
    rw [twigRounds,twig_round]
    let vs := List.finRange n
    let ps := sweepPass (meterMatrix vs read).1 U T (2*k) L 1 2
    let ts := twigTags U [viewPass ps]
    have hm : ts.length ≤ n := by
      simp only [ts,twigTags,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
      exact (List.length_filter_le _ _).trans List.length_finRange.le
    have ok : ∀ t ∈ acc ++ ts, t.1 < n ∧ t.2.length = n := by
      intro t ht
      rcases List.mem_append.mp ht with a|b
      · exact h t a
      · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp b
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
        exact ⟨v.isLt,by simp [packedMask]⟩
    obtain ⟨a,b,c⟩ := ih (T \ ps.2) (acc ++ ts) ok
    refine ⟨a,?_,c⟩
    exact b.trans (by rw [List.length_append,Nat.succ_mul]; omega)

theorem bud_cap {j c : ℕ} (hj : j ≤ c) (hn : n ≤ c) :
    2*(4*n)+1+j*n*(2*(2*n+1+4*n)+2) ≤ 24*(c+1)^3 := by
  calc
    _ ≤ 2*(4*c)+1+c*c*(2*(2*c+1+4*c)+2) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^2)]

def budPass (k K Z L M : ℕ) (bs : Tape) (xs : List ℚ) :=
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  (us,(twigRounds k L us xs k (ts,[])).2)

theorem bud_grid (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    budPass k K Z L (min M n) (packedMask S) (stretchRows (denseRows read)) =
      (packedMask grid.1.2,twigTags grid.1.2 (grid.2.map viewPass)) := by
  intro vs get m u grid
  have h : 128*Z = u := by simp [u,scaleWord_eq]
  have e := sprout_clip (packedMask grid.1.2) (256*(128*Z)) M (stretchRows (denseRows read))
  rw [show (packedMask grid.1.2).length = n by simp [packedMask]] at e
  rw [budPass,gate_grid read S k K Z L M,e,periphery_mask,h,twig_cover,List.nil_append]
  rfl

#print axioms bud_prefix
#print axioms bud_cap
#print axioms bud_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
