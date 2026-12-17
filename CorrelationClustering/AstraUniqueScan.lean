import CorrelationClustering.AstraListIndex

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {ι κ : Type*} [DecidableEq κ]

def scanZero (M : ℕ) (v : Cut.Vec κ) (js : List κ) :=
  js.all fun j => !nonzero M (word (v j))

omit [DecidableEq κ] in
theorem scanZero_spec {M : ℕ} (v : Cut.Vec κ) (js : List κ) (all : ∀ j, j ∈ js)
    (bound : ∀ j, Width M (v j)) : scanZero M v js = true ↔ v = 0 := by
  simp only [scanZero,List.all_eq_true,nonzero_spec (bound _),Bool.not_eq_true,
    decide_eq_false_iff_not,ne_eq,not_not]
  constructor
  · intro h
    funext j; simpa using h j (all j)
  · intro h j _
    rw [h]; rfl

/-- The caller passes the already deduplicated summation list. -/
def scanRow (js : List κ) (w : ℕ) (u : κ → ℤ) (d : ℤ) (δ : ℚ) (v : Cut.Vec κ) :=
  let z := accumulate w (fun j => word (u j)) (fun j => word (v j)) js
  let s := minus (w+1) z.1 (word d)
  let hit := leWord (w+1) (word (-δ)) s.1
  (!hit.1,z.2 + (s.2+hit.2))

def scanFirst (js : List κ) (w : ℕ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (δ : ℚ) (v : Cut.Vec κ) :
    List ι → Option ι × ℕ
  | [] => (none,0)
  | l::ls =>
    let hit := scanRow js w (A l) (b l) δ v
    if hit.1 then (some l,hit.2) else
    let tail := scanFirst js w A b δ v ls
    (tail.1,hit.2+tail.2)

theorem scanFirst_eq (ks : List κ) (w : ℕ) (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (δ : ℚ) (v : Cut.Vec κ) (ls : List ι) :
    scanFirst ks.dedup w A b δ v ls = firstBad ks w A b δ v ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [scanFirst,firstBad,ih]; rfl

def scanTest (js : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι)
    (w : Widths) (δ : ℚ) (v : Cut.Vec κ) :=
  let z := scanFirst js w.row A b δ v is
  (z.1.map (fun l j => (A l j : ℚ)),z.2)

theorem scanTest_eq (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι)
    (w : Widths) (δ : ℚ) (v : Cut.Vec κ) :
    scanTest ks.dedup A b is w δ v = liveTest ks A b is w δ v := by
  rw [scanTest,liveTest,scanFirst_eq]

def scanMove (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (w : Widths) (t : ℚ)
    (S : Cut.State κ) (a : Cut.Vec κ) :=
  let v := decodeVector cmp ks w.dir S.P a
  let dot := accumulate w.dot (fun j => word (a j)) (fun j => word (v.1.1 j)) js
  let f := rescale w.dot dot.1
  let y := decode f.1
  let state := decodeState ks w.move S a v.1.1 t y.1
  (((state.1,v.1.2),dot.2+f.2+(ks.length^2+ks.length)*Expr.charge w.move),
    v.2+y.2+state.2)

theorem scanMove_eq (cmp : κ → κ → Bool × ℕ) (ks : List κ) (w : Widths) (t : ℚ)
    (S : Cut.State κ) (a : Cut.Vec κ) :
    scanMove cmp ks ks.dedup w t S a = decodeMove cmp ks w t S a := rfl

#print axioms scanZero_spec
#print axioms scanFirst_eq
end CorrelationClustering.Astra.Exec.Bits
