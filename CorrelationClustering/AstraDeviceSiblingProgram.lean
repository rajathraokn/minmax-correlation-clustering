import CorrelationClustering.AstraDeviceSiblingLoop
import CorrelationClustering.AstraDeviceReleaseResult

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def siblingProgram {Q : Type} [Fintype Q] (p : Table Q) (entry : Q) :=
  seqTable (siblingLoop p entry) releaseResult (fun _ => .scan)

def siblingBudget {α : Type} (fee : α → ℕ) (cap : ℕ) (ds : List α) :=
  siblingTime fee cap ds+1+(3*cap+1)

theorem sibling_program {α β Q : Type} [Fintype Q] (p : Table Q) (entry : Q)
    (arg : α → SiblingInput) (value : α → β) (acc : List β → Tape)
    (fee : α → ℕ) (N cap : ℕ)
    (size : ∀ (prev : List β), prev.length ≤ N → (acc prev).length ≤ cap)
    (run : ∀ d (prev : List β), prev.length < N → ∃ i ≤ fee d, ∃ q,
      Stops p (entry,(arg d).fill (acc prev)) (q,[],acc (prev ++ [value d]),[],[]) i)
    (ds : List α) (len : ds.length ≤ N) :
    let T := siblingBudget fee cap ds
    let start := siblingFeed arg ds (acc [])
    let machine := siblingProgram p entry
    ∃ i ≤ T, Stops machine (.inl (.inr false),start)
        (.inr .back,[],acc (ds.map value),[],[]) i ∧
      ∀ j d, drive machine j (.inl (.inr false),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 9*T := by
  intro T start machine
  obtain ⟨i,hi,h⟩ := sibling_loop p entry arg value acc fee N cap size run ds [] (by simpa)
  rw [List.nil_append] at h
  have g := release_result (acc (ds.map value)) [] [] []
  rw [List.append_nil] at g
  have e := seq_stops (q := releaseResult) (fun _ => .scan) h g
  have lim := size (ds.map value) (by simpa)
  have bound : i+1+(3*(acc (ds.map value)).length+1) ≤ T := by unfold T siblingBudget; omega
  refine ⟨_,bound,e,fun j d hd => ?_⟩
  have shrink := drive_shrink e.1
  obtain ⟨jl,space⟩ := stops_space e hd
  refine ⟨jl,?_⟩
  have c : cap ≤ T := by unfold T siblingBudget; omega
  simp only [liftCfg,tapeSize,List.length_nil,Nat.zero_add,Nat.add_zero] at shrink space ⊢
  omega

#print axioms sibling_program
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
