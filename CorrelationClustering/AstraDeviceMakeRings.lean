import CorrelationClustering.AstraDeviceScanRings

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive DualPC where
  | start | rows | data | tag | done
  deriving Fintype

def dualFrame : Table DualPC
  | .start,_ => some (.rows,.push false,.push false,.stay,.stay)
  | .rows,(_,_,some true,some true) => some (.data,.stay,.stay,.pop,.pop)
  | .rows,(_,_,some false,some false) => some (.done,.stay,.stay,.pop,.pop)
  | .data,(_,_,some x,some y) => some (.tag,.push x,.push y,.pop,.pop)
  | .tag,_ => some (.rows,.push true,.push true,.stay,.stay)
  | _,_ => none

theorem dual_rows (x y : Tape) (len : x.length = y.length) (p q a t z v : Tape) :
    drive dualFrame (3*x.length+1) (.rows,protect p a,protect q t,protect x z,protect y v) =
      some (.done,protect (x.reverse ++ p) a,protect (y.reverse ++ q) t,z,v) := by
  induction x generalizing y p q with
  | nil => cases y with
    | nil => rfl
    | cons => simp at len
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append,List.length_cons,
        show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
      exact ih y (by simpa using len) (b::p) (c::q)

theorem dual_frame (x y : Tape) (len : x.length = y.length) (a t z v : Tape) :
    Stops dualFrame (.start,a,t,protect x z,protect y v)
      (.done,protect x.reverse a,protect y.reverse t,z,v) (3*x.length+2) := by
  have h := dual_rows x y len [] [] a t z v
  rw [List.append_nil,List.append_nil] at h
  exact ⟨h,rfl⟩

def makeRings := seqTable scanRings dualFrame (fun _ => .start)

def ringTime (rs : List RingRow) := 7*rs.length+3*ringCount rs+5

theorem make_rings (rs : List RingRow) (t z v : Tape) :
    Stops makeRings (.inl .start,ringInput rs t z v)
      (.inr .done,protect (rs.map Prod.fst) [],protect (rs.map ringFlag) t,z,v)
      (ringTime rs) := by
  have g := scan_rings rs [] t z v
  have h := dual_frame (rs.map Prod.fst).reverse (rs.map ringFlag).reverse (by simp) [] t z v
  rw [List.reverse_reverse,List.reverse_reverse,List.length_reverse,List.length_map] at h
  rw [show ringTime rs = 4*rs.length+3*ringCount rs+2+1+(3*rs.length+2) by unfold ringTime; omega]
  exact seq_stops (q := dualFrame) (fun _ => .start) g h

theorem grid_rings (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let rs := gridTests get S m u k
    let U := (sourceGrid (List.finRange n) get S m u L k M).1.1.1.1.2
    ∃ i, i+1 ≤ passBudget n ∧ Stops makeRings (.inl .start,ringInput rs t z v)
      (.inr .done,protect (packedMask S) [],protect (packedMask U) t,z,v) i := by
  intro rs U
  have h := make_rings rs t z v
  obtain ⟨s,w⟩ := grid_masks get S m u L k M
  unfold rs at h
  rw [s,w] at h
  refine ⟨_,?_,h⟩
  rw [ringTime,(grid_size get S m u k).1]
  have cnt := grid_count get S m u k
  apply le_trans (b := 7*n+3*(n*(n+n))+5+1) (by omega)
  unfold passBudget
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

#print axioms dual_rows
#print axioms dual_frame
#print axioms make_rings
#print axioms grid_rings
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
