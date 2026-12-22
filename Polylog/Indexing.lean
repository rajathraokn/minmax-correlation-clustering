import Polylog.Population
import Polylog.Address

/-! Address digits come directly from the two clocks. Subtract the
stamp at birth to avoid paying for time before the record existed.
No lists of visited stamps or ranks of distinct clocks are needed. -/
namespace Polylog.Work
open Finset Motion

structure Reading where
  start : ℚ
  now : ℚ
  size : ℕ
  z : ℚ

namespace Frame
variable (A : Scale) (F : Frame) (j : ℕ)
def index (r : Reading) :=
  let δ := allowance (F.b A j) r.z A.L
  stamp δ (F.b A j) r.now r.size - stamp δ (F.b A j) r.start 0

structure Seen (r : Reading) : Prop where
  range : 1 ≤ r.z * A.Z
  initial : 0 ≤ r.start
  mono : r.start ≤ r.now
  size : r.size ≤ F.k
  span : r.now-r.start ≤ 2*(F.X A j:ℚ)^2*(F.M A:ℚ)^2

variable {A F j} {r : Reading}
theorem index_lt (p : F.Valid A) (h : F.Seen A j r) : F.index A j r < F.X A j ^ 8 := by
  let δ := allowance (F.b A j) r.z A.L
  have hb : 0 < F.b A j := (Quota.parameters _).1
  have bp : (0:ℚ) < F.b A j := by exact_mod_cast hb
  have hu := p.params.zpos
  have hl := p.params.hl
  have pd : 0 < δ :=
    lt_of_lt_of_le (by unfold Motion.units; positivity)
      (precision_floor hl hu hb h.range)
  have st := stamp_mono pd bp h.mono (Nat.zero_le r.size)
  have a := stamp_span (x := r.start) (n := r.size) (m := 0) pd bp
    (h.initial.trans h.mono)
  have d := (div_le_div_of_nonneg_right h.span pd.le).trans
    (epoch_ratio hl hu hb h.range (p.major j).2.1 (p.population j) le_rfl)
  have w : 100*((r.size:ℚ)-(↑(0:ℕ):ℚ))/(F.b A j) ≤ 100*(F.X A j:ℚ) := by
    apply (div_le_iff₀ bp).mpr
    have e : (r.size:ℚ) ≤ (F.b A j:ℚ)*F.X A j := by
      exact_mod_cast h.size.trans (p.capacity.trans (p.population j))
    push_cast
    linarith
  have less : (F.index A j r:ℚ) < (F.X A j:ℚ)^8 := by
    change ((stamp δ (F.b A j) r.now r.size - stamp δ (F.b A j) r.start 0 : ℕ):ℚ) < _
    rw [Nat.cast_sub st]
    linarith only [a,d,w,epoch_budget (p.major j).1]
  exact_mod_cast less

theorem index_strict {s : Reading} (p : F.Valid A) (h : F.Seen A j r)
    (start : s.start = r.start) (z : s.z = r.z)
    (strict : stamp (allowance (F.b A j) r.z A.L) (F.b A j) r.now r.size <
      stamp (allowance (F.b A j) r.z A.L) (F.b A j) s.now s.size) :
    F.index A j r < F.index A j s := by
  have hb : 0 < F.b A j := (Quota.parameters _).1
  have hu := p.params.zpos
  have hl := p.params.hl
  have pd : 0 < allowance (F.b A j) r.z A.L :=
    lt_of_lt_of_le (by unfold Motion.units; positivity) (precision_floor hl hu hb h.range)
  have le := stamp_mono pd (show (0:ℚ) < F.b A j by exact_mod_cast hb) h.mono
    (Nat.zero_le r.size)
  simp only [index,start,z]
  omega

end Frame

structure Digit where
  level : ℕ
  outer : ℕ
  inner : ℕ
  branch : ℕ
  deriving DecidableEq

namespace Digit
def key (a : Digit) := (a.outer,a.inner,a.branch)
theorem unique {a b : Digit} (l : a.level = b.level) (e : a.key = b.key) : a = b := by
  cases a
  cases b
  simp_all [key]

def old (j i t : ℕ) : Digit := ⟨j,i,t,0⟩
def window (j i t P q w : ℕ) : Digit := ⟨j,i,t,1 + (q*P+w)⟩

theorem window_lt {X P q w : ℕ} (a : q < X^2) (b : w < P) :
    1 + (q*P+w) < 1+P*X^2 := by
  have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt a)
  rw [Nat.succ_mul,mul_comm (X^2)] at this
  omega

end Digit
end Polylog.Work
