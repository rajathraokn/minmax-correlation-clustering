import CorrelationClustering.AstraSeed

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ]

def seedQuestion (start : Cut.State κ) (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (rFee kFee : ℕ) (xs js : List κ) (ls : List ι) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (u : Settings) (s : List ι) :=
  let cache := cacheMask row ls s
  let g := fun i => (cache.1 i).1
  let signed := signedIds ls
  let out := clockScan key xs js m (signedTable g A) (signedRow g b) M
    signed.1 u.precision u.step u.rounds start
  let z := out.1
  let extra := cache.2 + (signed.2 + u.rounds * scanFee ls.length xs.length rFee kFee M + out.2)
  (z.1.1.1.isSome,z.1.1.2+z.1.2+z.2+extra)

def seedMeter (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (rFee kFee : ℕ) (xs js : List κ) (ls : List ι) (m : ℕ)
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) :=
  let u := prepare m js.length M
  let initial := seed κ js.length
  let z := listMeter (seedQuestion initial row key rFee kFee xs js ls m A b M u.1) ls []
  (z.1,z.2+u.2)

def seedSolve (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ) (a b : ℕ)
    (ls : List ι) (xs : List κ) (T : ι → κ → ℤ × ℕ) (c : ι → ℤ) (M : ℕ) :=
  let i := uniqueKeys row ls
  let j := uniqueKeys key xs
  let A := Matrix.of fun u v => (T u v).1
  let z := seedMeter row key a b xs j.1 ls (2*i.1.length) A c M
  let out := finishReads row key ls i.1 xs j.1 T c M z.1
  (out.1,i.2+j.2+z.2+out.2)

theorem seedSolve_eq (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ) (a b : ℕ)
    (ls : List ι) (xs : List κ) (T : ι → κ → ℤ × ℕ) (c : ι → ℤ) (M : ℕ)
    (ok : KeyCost key b) (all : ∀ i, i ∈ xs) :
    seedSolve row key a b ls xs T c M = solveReads row key a b ls xs T c M := by
  have eq := seed_eq (κ := κ) (unique_card all)
  simp only [seedSolve,solveReads,seedMeter,indexMeter,(uniqueKeys_spec ok xs).1,eq]
  rfl

#print axioms seedSolve_eq
end CorrelationClustering.Astra.Exec.Bits
