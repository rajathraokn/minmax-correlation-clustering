import CorrelationClustering.AstraCramer

namespace CorrelationClustering.Astra.Exec.Bits
inductive Expr
  | lit (x : ℚ)
  | add (x y : Expr)
  | mul (x y : Expr)

namespace Expr

def eval : Expr → ℚ
  | lit x => x
  | add x y => x.eval + y.eval
  | mul x y => x.eval * y.eval

def size : Expr → ℕ
  | lit _ => 1
  | add x y | mul x y => x.size + y.size + 1

def bounded (b : ℕ) : Expr → Prop
  | lit x => Width b x
  | add x y | mul x y => x.bounded b ∧ y.bounded b

def compute (w : ℕ) : Expr → Output
  | lit x => (word x,0)
  | add x y =>
    let u := x.compute w
    let v := y.compute w
    let z := plus (w+1) u.1 v.1
    (z.1,u.2+v.2+z.2)
  | mul x y =>
    let u := x.compute w
    let v := y.compute w
    let z := times (w+1) u.1 v.1
    (z.1,u.2+v.2+z.2)

theorem compute_spec {b w : ℕ} (e : Expr) (small : e.bounded b) (cap : e.size * (b+1) ≤ w) :
    (e.compute w).1 = word e.eval ∧ Width (e.size*(b+1)) e.eval ∧
    (e.compute w).2 ≤ e.size * scalarFee w := by
  induction e with
  | lit x =>
    simpa [eval,compute,size] using (show Width b x from small).mono (Nat.le_succ b)
  | add x y hx hy =>
    rw [size,Nat.succ_mul,add_mul] at cap
    rw [bounded] at small
    obtain ⟨a,u,c⟩ := hx small.1 (by omega)
    obtain ⟨d,v,f⟩ := hy small.2 (by omega)
    have ux := u.mono (by omega : x.size*(b+1) ≤ w)
    have vy := v.mono (by omega : y.size*(b+1) ≤ w)
    simp only [compute,eval,a,d,(plus_spec ux vy).1,size,Nat.succ_mul (x.size+y.size),add_mul]
    exact ⟨trivial,(u.add v).mono (by omega),
      Nat.add_le_add (Nat.add_le_add c f) (scalar_cost ux vy).2.2.1⟩
  | mul x y hx hy =>
    rw [size,Nat.succ_mul,add_mul] at cap
    rw [bounded] at small
    obtain ⟨a,u,c⟩ := hx small.1 (by omega)
    obtain ⟨d,v,f⟩ := hy small.2 (by omega)
    have ux := u.mono (by omega : x.size*(b+1) ≤ w)
    have vy := v.mono (by omega : y.size*(b+1) ≤ w)
    simp only [compute,eval,a,d,(times_spec ux vy).1,size,Nat.succ_mul (x.size+y.size),add_mul]
    exact ⟨trivial,(u.mul v).mono (by omega),
      Nat.add_le_add (Nat.add_le_add c f) (scalar_cost ux vy).1⟩

/-- Scalar formulas for the new center and inverse shape matrix. -/
def center (c t f v : ℚ) := add (lit c) (mul (lit t) (mul (lit f) (lit v)))

def shape (x t f a d : ℚ) :=
  mul (add (lit 1) (mul (lit (-2)) (mul (lit t) (lit t))))
    (add (lit x) (mul (lit t) (mul (mul (lit f) (lit a)) (mul (lit f) (lit d)))))

def cell (b : ℕ) (e : Expr) := compute (19*(b+1)) e

def charge (b : ℕ) := 19 * scalarFee (19*(b+1))

theorem cell_spec {b : ℕ} (e : Expr) (h : e.bounded b) (le : e.size ≤ 19) :
    unpackRat (cell b e).1 = e.eval ∧ (cell b e).2 ≤ charge b := by
  obtain ⟨eq,_,cost⟩ := compute_spec e h (Nat.mul_le_mul_right _ le)
  exact ⟨by rw [cell,eq,unpackRat,word,Rat.num_divInt_den],
    cost.trans (Nat.mul_le_mul_right _ le)⟩

theorem center_spec {b : ℕ} {c t f v : ℚ} (hc : Width b c) (ht : Width b t)
    (hf : Width b f) (hv : Width b v) :
    unpackRat (cell b (center c t f v)).1 = c+t*(f*v) ∧ (cell b (center c t f v)).2 ≤ charge b :=
  cell_spec _ ⟨hc,ht,hf,hv⟩ (by simp [center,size])

theorem shape_spec {b : ℕ} {x t f a d : ℚ} (hb : 2 ≤ b) (hx : Width b x) (ht : Width b t)
    (hf : Width b f) (ha : Width b a) (hd : Width b d) :
    unpackRat (cell b (shape x t f a d)).1 = (1-2*t^2)*(x+t*((f*a)*(f*d))) ∧
      (cell b (shape x t f a d)).2 ≤ charge b := by
  have one : Width b 1 := Width.mono (a := 2) (by unfold Width; decide) hb
  have two : Width b (-2) := Width.mono (a := 2) (by unfold Width; decide) hb
  have h : (shape x t f a d).bounded b := ⟨⟨one,two,ht,ht⟩,hx,ht,⟨hf,ha⟩,hf,hd⟩
  obtain ⟨eq,le⟩ := cell_spec _ h (by simp [shape,size])
  exact ⟨eq.trans (by simp only [shape,eval]; ring),le⟩

#print axioms compute_spec
#print axioms shape_spec
end Expr
end CorrelationClustering.Astra.Exec.Bits
