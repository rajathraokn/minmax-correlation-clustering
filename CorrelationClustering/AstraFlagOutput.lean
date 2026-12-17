import CorrelationClustering.AstraFlagRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagTest (a b : Mark (Fin n)) :=
  let p := flagPair a
  let q := flagPair b
  let s := labelTest p.1 q.1
  let t := labelTest p.2 q.2
  (s.1 && t.1,s.2+t.2)

theorem flagTest_spec (a b : Mark (Fin n)) :
    ((flagTest a b).1 = true ↔ a = b) ∧ (flagTest a b).2 ≤ 2*vertexFee n := by
  obtain ⟨eq,h⟩ := labelTest_spec (flagPair a).1 (flagPair b).1
  obtain ⟨eq',h'⟩ := labelTest_spec (flagPair a).2 (flagPair b).2
  unfold flagTest
  simp only [Bool.and_eq_true,eq,eq']
  refine ⟨⟨fun ⟨s,t⟩ => ?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩,by omega⟩
  calc a = _ := (flagDecode_pair a).symm
    _ = b := by rw [s,t,flagDecode_pair]

#print axioms flagTest_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def codeTest : List (Mark (Fin n)) → List (Mark (Fin n)) → Bool × ℕ
  | [], [] => (true,1)
  | a::as, b::bs =>
    let z := flagTest a b
    if z.1 then
      let r := codeTest as bs
      (r.1,z.2+r.2)
    else (false,z.2)
  | _, _ => (false,1)

def codeFee (n k : ℕ) := 1+k*(2*vertexFee n)

theorem codeTest_spec (a b : List (Mark (Fin n))) :
    ((codeTest a b).1 = true ↔ a = b) ∧ (codeTest a b).2 ≤ codeFee n b.length := by
  unfold codeFee
  induction b generalizing a with
  | nil => cases a <;> simp [codeTest]
  | cons y ys ih =>
    cases a with
    | nil => simp [codeTest]
    | cons x xs =>
      obtain ⟨e,b⟩ := flagTest_spec x y
      obtain ⟨q,h⟩ := ih xs
      rw [codeTest,List.length_cons,Nat.succ_mul]
      split
      · next t => exact ⟨by simp only [q,List.cons.injEq,e.mp t,true_and],by dsimp only; omega⟩
      · next t =>
        have ne := mt e.mpr t
        exact ⟨by simp [ne],by dsimp only; omega⟩

#print axioms codeTest_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def heavyScan (xs : List (Fin n)) (U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) :=
  let h := filterScan (fun v => codeTest (f v) b) (enumerate xs U)
  (h.1.toFinset,h.2)

theorem heavyScan_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) :
    (heavyScan xs U f b).1 = U.filter (fun v => f v = b) ∧
    (heavyScan xs U f b).2 ≤ xs.length * codeFee n b.length := by
  constructor
  · have eq (v) : (codeTest (f v) b).1 = decide (f v = b) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,(codeTest_spec _ _).1])
    simp only [heavyScan,filterScan,eq,← enum_filter,enum_eq all]
  · exact (filterScan_cost (fun v => codeTest (f v) b) _ (enumerate xs U)
      (fun v _ => (codeTest_spec (f v) b).2)).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

#print axioms heavyScan_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev SplitCode (n : ℕ) := List (Mark (Fin n)) × Option (Fin n)

def splitRead (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) (v : Fin n) :=
  let a := f v
  let t := codeTest a b
  if t.1 then
    let h := chargedLabel (fun i => some (g i)) v
    ((a,h.1),t.2+h.2)
  else ((a,none),t.2)

theorem splitRead_spec (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) (v : Fin n) :
    (splitRead f b g v).1 = splitKey f b g v ∧
    (splitRead f b g v).2 ≤ codeFee n b.length + (n+2)^8 := by
  obtain ⟨t,c⟩ := codeTest_spec (f v) b
  obtain ⟨e,h⟩ := chargedLabel_spec (fun i => some (g i)) v
  simp only [splitRead,splitKey,t,e]
  split
  · exact ⟨rfl,Nat.add_le_add c h⟩
  · exact ⟨rfl,c.trans (Nat.le_add_right _ _)⟩

#print axioms splitRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def splitCompare (a b : SplitCode n) :=
  let s := codeTest a.1 b.1
  let t := labelTest a.2 b.2
  (s.1 && t.1,s.2+t.2)

theorem splitCompare_spec (a b : SplitCode n) :
    ((splitCompare a b).1 = true ↔ a = b) ∧
    (splitCompare a b).2 ≤ codeFee n b.1.length + vertexFee n := by
  obtain ⟨e,c⟩ := codeTest_spec a.1 b.1
  obtain ⟨q,d⟩ := labelTest_spec a.2 b.2
  exact ⟨by simp only [splitCompare,Bool.and_eq_true,e,q,Prod.ext_iff],Nat.add_le_add c d⟩

#print axioms splitCompare_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
