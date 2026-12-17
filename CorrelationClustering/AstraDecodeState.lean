import CorrelationClustering.AstraDecodeCache

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {xs : List κ}
variable {cmp : κ → κ → Bool × ℕ} {priceKey : ℕ}

def decodeState (ks : List κ) (b : ℕ) (S : Cut.State κ) (a v : Cut.Vec κ) (t f : ℚ) :
    Cut.State κ × ℕ :=
  let P := charged ks (fun _ => (0 : ℚ)) fun j =>
    charged ks 0 fun k => decode (Expr.cell b (Expr.shape (S.P j k) t f (a j) (a k))).1
  let c := charged ks 0 fun j => decode (Expr.cell b (Expr.center (S.c j) t f (v j))).1
  (⟨Matrix.of P.1,c.1⟩,P.2+c.2)

theorem decodeState_eq (all : ∀ j, j ∈ xs) (b : ℕ) (S : Cut.State κ) (a v : Cut.Vec κ)
    (t f : ℚ) : (decodeState xs b S a v t f).1 = buildState xs b S a v t f := by
  simp only [decodeState,buildState,charged_eq all,decode_eq,Elim.table_eq all,Elim.store_eq all]

theorem decodeState_cost (ks : List κ) (b : ℕ) (S : Cut.State κ) (a v : Cut.Vec κ)
    (t f : ℚ) (hb : 2 ≤ b) (mat : ∀ j k, Width b (S.P j k)) (ctr : ∀ j, Width b (S.c j))
    (ha : ∀ j, Width b (a j)) (hv : ∀ j, Width b (v j)) (ht : Width b t) (hf : Width b f) :
    (decodeState ks b S a v t f).2 ≤ (ks.length^2+ks.length)*scalarFee (19*(b+1)) := by
  have one : Width b 1 := Width.mono (a := 2) (by unfold Width; decide) hb
  have two : Width b (-2) := Width.mono (a := 2) (by unfold Width; decide) hb
  rw [add_mul,sq,mul_assoc]
  apply Nat.add_le_add
  · apply charged_cost
    intro j
    apply charged_cost
    intro k
    exact cell_decode _ ⟨⟨one,two,ht,ht⟩,mat j k,ht,⟨hf,ha j⟩,hf,ha k⟩ (by simp [Expr.shape,Expr.size])
  · apply charged_cost
    intro j
    exact cell_decode _ ⟨ctr j,ht,hf,hv j⟩ (by simp [Expr.center,Expr.size])

def decodeMove (cmp : κ → κ → Bool × ℕ) (ks : List κ) (w : Widths) (t : ℚ) (S : Cut.State κ) (a : Cut.Vec κ) :=
  let v := decodeVector cmp ks w.dir S.P a
  let dot := accumulate w.dot (fun j => word (a j)) (fun j => word (v.1.1 j)) ks.dedup
  let f := rescale w.dot dot.1
  let y := decode f.1
  let state := decodeState ks w.move S a v.1.1 t y.1
  (((state.1,v.1.2),dot.2+f.2+(ks.length^2+ks.length)*Expr.charge w.move),
    v.2+y.2+state.2)

variable [Fintype κ]

theorem decodeMove_eq (ok : KeyCost cmp priceKey) (all : ∀ j, j ∈ xs) (M i : ℕ) (S : Cut.State κ) (a : Cut.Vec κ) (r : ℕ) :
    let p := Fintype.card κ
    (decodeMove cmp xs ⟨r,Cut.dirBits p M i,Cut.dotBits p M i,moveBits p M i⟩
      (Cut.step p) S a).1 = wordMove xs M i S a := by
  simp only [decodeMove,wordMove,decodeVector_eq ok all,decode_eq,decodeState_eq all]

#print axioms decodeState_cost
#print axioms decodeMove_eq
end CorrelationClustering.Astra.Exec.Bits
