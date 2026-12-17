import CorrelationClustering.AstraRootSearch
import CorrelationClustering.AstraZeroScan
import CorrelationClustering.AstraMixRoot

namespace CorrelationClustering.Astra.Exec.Mix
variable {n : ℕ}

def dispatch [DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  let z := searchDB db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some a =>
    if n = 0 then (id,z.2)
    else
      let xs := List.finRange n
      let out := if a.B = 0 then zero xs a.read else finish xs a.B r a.read
      (out.1,z.2+out.2)

def roundFee (n r : ℕ) :=
  let C := scaleCap n r
  zeroFee n r + ((C+C)+(C+C))

theorem dispatch_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    let a := dispatch (reload G r).1 r (reload_aligned G r)
    let b := readScale (reload G r).1 r (reload_aligned G r)
    a.1 = b.1 ∧ a.2 ≤ b.2 + roundFee n r := by
  let db := (reload G r).1
  let h := reload_aligned G r
  have eq := (readTrials_spec G r n le_rfl).1
  rw [← searchDB_eq] at eq
  simp only [project,view] at eq
  simp only [dispatch,readScale,← searchDB_eq,project]
  cases hit : (searchDB db r h n le_rfl).1 with
  | none =>
    unfold db h at hit
    simp [hit]
  | some a =>
    unfold db h at hit
    rw [hit,Option.map_some] at eq
    have e := eq.symm
    simp only [hit,Option.map_some,view]
    split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    next hn =>
      have all : ∀ i : Fin n, i ∈ List.finRange n := by simp
      have nd := List.nodup_finRange n
      have safe := chosen_width all nd G r a.B (values a.read) (by rwa [List.length_finRange])
      have cost := a.paid
      rw [List.length_finRange] at safe
      split
      · have child := safe 0 r _ (zero_add _) .start
        have z := zero_spec all a.read (by simpa using child) (r := r) (by simpa using cost)
        rw [List.length_finRange] at z
        refine ⟨z.1,?_⟩
        dsimp only [roundFee]
        omega
      next hb =>
        have size : a.B ≤ n := chosen_le _ _ _ _ _ _ e
        have z := finish_spec all nd a.B r (values a.read) (by simpa using Nat.pos_of_ne_zero hn)
          (by simpa using size) (by simpa using safe) a.read rfl (by simpa using cost)
        rw [List.length_finRange] at z
        refine ⟨z.1,?_⟩
        dsimp only [roundFee]
        omega

#print axioms dispatch_spec
end CorrelationClustering.Astra.Exec.Mix
