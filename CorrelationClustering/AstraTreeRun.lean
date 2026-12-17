import CorrelationClustering.AstraLocalQuery

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {n : ℕ}

def treeEval (xs : List V) (B k : ℕ) :
    ℕ → Finset V → ℕ → ℕ → Query V → Result V
  | 0, _, _, _, _ => (id,1)
  | r+1, S, K, Z, w =>
    let p := Bits.scaleWord k Z
    let m := (Bits.Radial.count K Z).1
    let tab := readMatrix xs w
    let d := tab.1
    let u := Bits.thresholdWord B Z r
    let n := xs.length
    let H := Bits.Radial.room xs d m k Z
    radialLayer xs d S m p.1.1 p.1.2.1 k u.1
      (fun P => treeEval xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs =>
        let l := qs.toFinset.card
        let tr := binaryTree xs d qs
        (treeEval xs B k r A l p.1.2.2 (localQuery xs w d tr.1 l),tr.2))
      (fun g c => 1+n*n+m+k*(2*k)+(tab.2+g)+u.2+p.2+c+
        Bits.Radial.reserve n (tab.2+g) H)

theorem treeEval_eq {xs : List V} (all : ∀ i, i ∈ xs) (B k r : ℕ) (S : Finset V) (K Z : ℕ) (w : Query V) :
    treeEval xs B k r S K Z w = radialEval xs B k r S K Z w := by
  induction r generalizing S K Z w with
  | zero => rfl
  | succ r ih => simp only [treeEval,radialEval,binaryTree_eq,localQuery_eq all,ih]

def treeRoot (xs : List V) (B r : ℕ) (w : Col V → ℚ) :=
  let p := Bits.startWord xs.length r
  let z := treeEval xs B p.1.1 r xs.toFinset 1 p.1.2 (fun c => (w c,1))
  (z.1,z.2+p.2)

def treeProc (n r : ℕ) : RoundProc n := fun dec B w =>
  @treeRoot (Fin n) dec (List.finRange n) B r w

theorem treeProc_eq (n r : ℕ) : treeProc n r = radialProc n r := by
  funext dec B w
  simp only [treeProc,radialProc,treeRoot,radialRoot,treeEval_eq (by simp : ∀ i : Fin n, i ∈ List.finRange n)]

def treeRun (G : SignedGraph (Fin n)) (r : ℕ) := drive G r (treeProc n r)
def treeWork (G : SignedGraph (Fin n)) (r : ℕ) := driveWork G r (treeProc n r)

theorem treeRun_eq (G : SignedGraph (Fin n)) (r : ℕ) :
    treeRun G r = radialRun G r := by rw [treeRun,treeProc_eq,radialRun]

theorem tree_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := treeRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ treeWork G r ∧ treeWork G r ≤ n^(800360*⌈1/ε⌉₊)) := by
  simpa only [treeRun_eq,treeWork,treeProc_eq,radialWork] using radial_fin G ε he q

#print axioms treeRun_eq
#print axioms tree_fin
end CorrelationClustering.Astra.Exec
