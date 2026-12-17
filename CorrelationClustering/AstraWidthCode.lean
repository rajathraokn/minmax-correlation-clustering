import CorrelationClustering.AstraPrepare

namespace CorrelationClustering.Astra.Exec.Bits
open LP Code

def inputCode (p M i : ℕ) :=
  let L := lit 4 * (lit p + lit 1)
  let s := lit 4 + lit p + lit M + L + lit i
  lit i + lit M + (L + lit i * (s * lit 2 + stepCode p * lit 3))

def detCode (p : ℕ) (b : Code) := lit p * lit p + b * lit p

def dirCode (p M i : ℕ) := detCode p (inputCode p M i)

def dotCode (p M i : ℕ) := lit p * (lit M + dirCode p M i + lit 1)

def centerCode (p M i : ℕ) :=
  lit i * (stepCode p + (dotCode p M i + lit 1 + dirCode p M i) + lit 1)

def rowCode (m p M i : ℕ) :=
  lit p * (lit M + centerCode p M i + lit 1) + lit M + lit 1 + radiusWidthCode m p M

def moveCode (p M i : ℕ) :=
  lit 2 + lit M + stepCode p + inputCode p M i + centerCode p M i +
    dirCode p M i + (dotCode p M i + lit 1)

structure Widths where
  row : ℕ
  dir : ℕ
  dot : ℕ
  move : ℕ

def widths (m p M i : ℕ) : Widths × ℕ :=
  let r := (rowCode m p M i).run
  let d := (dirCode p M i).run
  let z := (dotCode p M i).run
  let b := (moveCode p M i).run
  (⟨r.1,d.1,z.1,b.1⟩,r.2+d.2+z.2+b.2)

theorem widths_eq (m p M i : ℕ) :
    (widths m p M i).1 = ⟨rowBits m p M i,Cut.dirBits p M i,Cut.dotBits p M i,moveBits p M i⟩ := by
  simp only [widths,run_val,rowCode,moveCode,centerCode,dotCode,dirCode,detCode,inputCode,
    stepCode,radiusWidthCode,eval_lit,eval_add,eval_mul]
  rfl

theorem widths_cost {m p M H i : ℕ} (big : 128 ≤ H) (hm : m ≤ H) (hp : p ≤ H)
    (hc : M ≤ H) (hi : i ≤ H) : (widths m p M i).2 ≤ H^178 := by
  have two : 2 ≤ H := by omega
  have c (n : ℕ) (h : n ≤ 128) := leaf two (h.trans big)
  have x := leaf two hp
  have y := leaf two hc
  have t := leaf two hi
  have a := c 1 (by decide)
  have b := c 2 (by decide)
  have f := c 4 (by decide)
  have j := c 3 (by decide)
  have s := (leaf two big).mul (x.add a)
  have z := ((x.add a).mul (y.add a)).mul
    ((((j.mul x).add (c 5 (by decide))).mul ((leaf two hm).add b)).add a)
  have l := f.mul (x.add a)
  have g := (((f.add x).add y).add l).add t
  have inp : Code.Fits H (inputCode p M i) 22 :=
    ((t.add y).add (l.add (t.mul ((g.mul b).add (s.mul j))))).widen (by decide)
  have d : Code.Fits H (dirCode p M i) 26 :=
    ((x.mul x).add (inp.mul x)).widen (by decide)
  have u : Code.Fits H (dotCode p M i) 32 := (x.mul ((y.add d).add a)).widen (by decide)
  have cen : Code.Fits H (centerCode p M i) 42 :=
    (t.mul ((s.add ((u.add a).add d)).add a)).widen (by decide)
  have r : Code.Fits H (rowCode m p M i) 56 :=
    ((((x.mul ((y.add cen).add a)).add y).add a).add z).widen (by decide)
  have v : Code.Fits H (moveCode p M i) 56 :=
    ((((((b.add y).add s).add inp).add cen).add d).add (u.add a)).widen (by decide)
  exact (Rate.plus two (Rate.plus two (Rate.plus two r.cost.2 d.cost.2) u.cost.2) v.cost.2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms widths_eq
#print axioms widths_cost
end CorrelationClustering.Astra.Exec.Bits
