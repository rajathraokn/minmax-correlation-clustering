import CorrelationClustering.AstraZeroRows

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {V : Type*} {n r : ℕ}

def first (xs : List V) (d : V → V → ℚ) (b : V) : List V → V × ℕ
  | [] => (b,0)
  | a :: rest =>
    let t := sameRow d a b xs
    if t.1 then (a,t.2)
    else
      let z := first xs d b rest
      (z.1,t.2+z.2)

variable [DecidableEq V] {w : Col V → ℚ} {xs : List V}

theorem first_spec (safe : SafeState n r r w) (xs : List V) (b : V) (ls : List V) :
    let z := first xs (distance w) b ls
    z.1 = (ls.find? (fun a => decide (xs.map (distance w a) = xs.map (distance w b)))).getD b ∧
    z.2 ≤ ls.length * (xs.length * unitCost (mixBits n r)) := by
  induction ls with
  | nil => simp [first]
  | cons a ls ih =>
    obtain ⟨eq,pay⟩ := sameRow_spec safe a b xs
    obtain ⟨tail,le⟩ := ih
    rw [first,List.length_cons,Nat.succ_mul ls.length,add_comm (ls.length*_)]
    simp only [eq,List.find?_cons]
    cases decide (xs.map (distance w a) = xs.map (distance w b))
    · exact ⟨tail,Nat.add_le_add pay le⟩
    · exact ⟨rfl,pay.trans (Nat.le_add_right _ _)⟩

def zero (xs : List V) (read : Query V) :=
  let tab := readMatrix xs read
  let z := tabulate xs (fun x => first xs tab.1 x xs) id
  (z.1,tab.2+z.2)

def zeroFee (n r : ℕ) := n^2 * allowance n r r + n * (n * (n * unitCost (mixBits n r)))

theorem zero_spec (all : ∀ i, i ∈ xs) (read : Query V)
    (safe : SafeState xs.length r r (values read))
    (cost : Budget read r (allowance xs.length r 0)) :
    (zero xs read).1 = (zeroTable xs (values read)).1 ∧ (zero xs read).2 ≤ zeroFee xs.length r := by
  have lab := tabulate_spec all (fun x => first xs (distance (values read)) x xs) id
    (zeroLabels xs (values read)) _ (fun x => first_spec safe xs x xs)
  simp only [zero,readMatrix_eq all,(zeroTable_spec all (values read)).1]
  exact ⟨lab.1,Nat.add_le_add (matrix_le xs read (Nat.zero_le _) cost) lab.2⟩

#print axioms zero_spec
end CorrelationClustering.Astra.Exec.Mix
