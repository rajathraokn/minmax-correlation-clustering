import CorrelationClustering.AstraFieldExpr
import CorrelationClustering.AstraScaleBits
import CorrelationClustering.AstraSeparateBits

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}

def moveBits (p M i : ℕ) :=
  2 + M + 128*(p+1) + Cut.inputBits p M i + Cut.centerBits p M i +
    Cut.dirBits p M i + (Cut.dotBits p M i + 1)

def moveFee (l p M i : ℕ) :=
  p*(scalarFee (Cut.dotBits p M i) + scalarFee (Cut.dotBits p M i)) +
    scaleFee (Cut.dotBits p M i) + (l^2+l)*Expr.charge (moveBits p M i)

def buildState (ks : List κ) (b : ℕ) (S : Cut.State κ) (a v : Cut.Vec κ) (t f : ℚ) :
    Cut.State κ :=
  let P := Matrix.of fun j k => unpackRat
    (Expr.cell b (Expr.shape (S.P j k) t f (a j) (a k))).1
  let c := fun j => unpackRat (Expr.cell b (Expr.center (S.c j) t f (v j))).1
  ⟨(Elim.table ks P).1,(Elim.store ks 0 c).1⟩

omit [Fintype κ] in
theorem buildState_eq (ks : List κ) (b : ℕ) (S : Cut.State κ) (a v : Cut.Vec κ) (t f : ℚ)
    (hb : 2 ≤ b) (mat : ∀ j k, Width b (S.P j k)) (ctr : ∀ j, Width b (S.c j))
    (ha : ∀ j, Width b (a j)) (hv : ∀ j, Width b (v j)) (ht : Width b t) (hf : Width b f) :
    buildState ks b S a v t f =
      ⟨(Elim.table ks (Cut.narrow S.P (f • a) t)).1,(Elim.store ks 0 (S.c + t • (f • v))).1⟩ := by
  have P : (Matrix.of fun j k => unpackRat
      (Expr.cell b (Expr.shape (S.P j k) t f (a j) (a k))).1) = Cut.narrow S.P (f • a) t :=
    Matrix.ext fun j k => (Expr.shape_spec hb (mat j k) ht hf (ha j) (ha k)).1
  have c : (fun j => unpackRat (Expr.cell b (Expr.center (S.c j) t f (v j))).1) =
      S.c + t • (f • v) := funext fun j => (Expr.center_spec (ctr j) ht hf (hv j)).1
  rw [buildState,P,c]

/-- Separate the Cramer charge from the new dot, scaling and cell work. -/
def wordMove (ks : List κ) (M i : ℕ) (S : Cut.State κ) (a : Cut.Vec κ) :
    (Cut.State κ × ℕ) × ℕ :=
  let p := Fintype.card κ
  let v := vector ks (Cut.dirBits p M i) S.P a
  let w := Cut.dotBits p M i
  let dot := accumulate w (fun j => word (a j)) (fun j => word (v.1 j)) ks.dedup
  let f := rescale w dot.1
  let b := moveBits p M i
  ((buildState ks b S a v.1 (Cut.step p) (unpackRat f.1),v.2),
    dot.2+f.2+(ks.length^2+ks.length)*Expr.charge b)

theorem wordMove_spec (all : ∀ j, j ∈ xs) (M i : ℕ) (S : Cut.State κ) (a : Cut.Vec κ)
    (state : Elim.StateWidth M i S) (cut : Elim.CutWidth xs M i S a)
    (ha : ∀ j, Width M (a j)) :
    let p := Fintype.card κ
    (wordMove xs M i S a).1 = move xs (Cut.dirBits p M i) S a ∧
    (wordMove xs M i S a).2 ≤ moveFee xs.length p M i := by
  let p := Fintype.card κ
  let v := (vector xs (Cut.dirBits p M i) S.P a).1
  have h : Elim.Systems xs (Cut.dirBits p M i) S.P a := cut.1
  have eq : v = (Elim.direction xs S.P a).1 := by unfold v; rw [vector_eq all h]
  have hv : ∀ j, Width (Cut.dirBits p M i) (v j) := by rw [eq]; exact cut.2.1
  obtain ⟨dot,small,le⟩ := dot_spec all a v ha hv (le_refl (Cut.dotBits p M i))
  have sw : Width (Cut.dotBits p M i) (a ⬝ᵥ v) := small
  obtain ⟨f,cost⟩ := rescale_spec sw
  have build := buildState_eq xs (moveBits p M i) S a v (Cut.step p) (Cut.factor (a ⬝ᵥ v))
    (by unfold moveBits; omega)
    (fun j k => (state.2 j k).mono (by unfold p moveBits; omega))
    (fun j => (state.1 j).mono (by unfold p moveBits; omega))
    (fun j => (ha j).mono (by unfold moveBits; omega))
    (fun j => (hv j).mono (by unfold moveBits; omega))
    ((Width.step p).mono (by unfold moveBits; omega))
    (sw.scale.mono (by unfold moveBits; omega))
  have read (x : ℚ) : unpackRat (word x) = x := Rat.num_divInt_den x
  unfold v p at dot le f cost build
  simp only [wordMove,move,dot,f,read,build,moveFee]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add le cost) _⟩

#print axioms wordMove_spec
end CorrelationClustering.Astra.Exec.Bits
