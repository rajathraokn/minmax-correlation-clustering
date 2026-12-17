import CorrelationClustering.AstraSignedIds
import CorrelationClustering.AstraIndexFee

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] [Fintype κ] [Fintype ι]
  {ks : List κ} {ids : List ι} {rc : ι → ι → Bool × ℕ} {a : ℕ}

def indexQuestion (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (rFee kFee : ℕ) (xs js : List κ) (ls : List ι) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (u : Settings) (s : List ι) :=
  let cache := cacheMask row ls s
  let g := fun i => (cache.1 i).1
  let signed := signedIds ls
  let out := clockScan key xs js m (signedTable g A) (signedRow g b) M
    signed.1 u.precision u.step u.rounds (Cut.start κ)
  let z := out.1
  let extra := cache.2 + (signed.2 + u.rounds * scanFee ls.length xs.length rFee kFee M + out.2)
  (z.1.1.1.isSome,z.1.1.2+z.1.2+z.2+extra)

theorem indexQuestion_spec (ok : KeyCost rc a) (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (key : κ → κ → Bool × ℕ) (kFee : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (u : Settings) (small : ∀ i j, |A i j| ≤ M)
    (s : List ι) (len : s.length ≤ ids.length) :
    let z := indexQuestion rc key a kFee ks ks.dedup ids (2*ids.dedup.length) A b M u s
    let y := liveQuestion key ks A b M ids u s.toFinset
    z.1 = y.1 ∧ z.2 ≤ y.2 + askFee ids.length ks.length a kFee M u.rounds := by
  obtain ⟨eq,_,le⟩ := cacheMask_spec ok ri s len
  obtain ⟨table,targetEq,_,_⟩ := flag_tables s.toFinset A b
  have sm (i j) : |(-(paired A s.toFinset)) i j| ≤ M := by
    simpa using paired_bound A s.toFinset M small i j
  have size : 2*ids.dedup.length = Fintype.card (Bool × ι) := by
    rw [unique_card ri,Fintype.card_prod,Fintype.card_bool]
  have time := clockScan_spec key ks ks.dedup (Fintype.card (Bool × ι)) (-(paired A s.toFinset))
    (-(target b s.toFinset)) M ([false,true].product ids) u.precision u.step u.rounds (Cut.start κ)
  simp only [indexQuestion,signedIds_spec,liveQuestion,eq,table,targetEq,size,time.1,
    scanCuts_eq kj key _ (-(target b s.toFinset)) M ([false,true].product ids) u.precision u.step u.rounds 0 (Cut.start κ) sm,askFee]
  exact ⟨trivial,Nat.add_le_add_left (Nat.add_le_add le (Nat.add_le_add_left time.2 _)) _⟩

def indexMeter (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (rFee kFee : ℕ) (xs js : List κ) (ls : List ι) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) :=
  let u := prepare m js.length M
  let z := listMeter (indexQuestion row key rFee kFee xs js ls m A b M u.1) ls []
  (z.1,z.2+u.2)

theorem indexMeter_spec (ok : KeyCost rc a) (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (key : κ → κ → Bool × ℕ) (kFee : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (pos : 1 ≤ M) (small : ∀ i j, |A i j| ≤ M) :
    let z := indexMeter rc key a kFee ks ks.dedup ids (2*ids.dedup.length) A b M
    let y := liveMeter key ks A b M ids
    z.1.toFinset = y.1 ∧ z.1.length ≤ ids.length ∧
    z.2 ≤ y.2 + ids.length*(askFee ids.length ks.length a kFee M (steps ι κ M)+1) := by
  let u := prepare (Fintype.card (Bool × ι)) (Fintype.card κ) M
  obtain ⟨eq,len,le⟩ := listMeter_spec _ _ _ _
    (indexQuestion_spec ok ri kj key kFee A b M u.1 small) ids [] (by simp)
  have size : 2*ids.dedup.length = Fintype.card (Bool × ι) := by
    rw [unique_card ri,Fintype.card_prod,Fintype.card_bool]
  have rounds : u.1.rounds = steps ι κ M := by unfold u; rw [prepare_eq _ _ _ pos]; rfl
  rw [rounds] at le
  simp only [List.toFinset_nil] at eq le
  simp only [indexMeter,liveMeter,unique_card kj]
  rw [size] at eq len le ⊢
  refine ⟨eq,len,?_⟩
  rw [add_right_comm _ _ (ids.length * _)]
  exact Nat.add_le_add_right le _

#print axioms indexQuestion_spec
#print axioms indexMeter_spec
end CorrelationClustering.Astra.Exec.Bits
