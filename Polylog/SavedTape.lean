import Polylog.TailTrack

/-! A tape is an array of domains, prices and row-major vectors. No
fallback computation is stored. The sorted vertex lookup generalizes
the previous AstraLabelWords memoRead argument to arbitrary finite
ordered vertex types. -/
namespace Polylog.Fund
open Work Shared Finset

namespace Packed
variable {V : Type} [LinearOrder V] [Fintype V]

def pairs (V : Type) [LinearOrder V] [Fintype V] :=
  let vs := (univ : Finset V).sort
  vs ×ˢ vs

theorem length (V : Type) [LinearOrder V] [Fintype V] :
    (pairs V).length = (Fintype.card V)^2 := by
  simp only [pairs,List.length_product,length_sort,card_univ,pow_two]

theorem covers (v : V × V) : v ∈ pairs V := by rcases v with ⟨_,_⟩; simp [pairs,List.mem_product]

structure Point (V : Type) [LinearOrder V] [Fintype V] where
  data : Array ℚ
  size : data.size = (pairs V).length

def point (f : V × V → ℚ) : Point V :=
  ⟨((pairs V).map f).toArray,by simp⟩

def Point.read (p : Point V) (x : V × V) :=
  p.data[(pairs V).idxOf x]'(by rw [p.size]; exact List.idxOf_lt_length_iff.mpr (covers x))

theorem point_read (f : V × V → ℚ) : (point f).read = f := by
  funext x
  simp only [Point.read,point,List.getElem_toArray,List.getElem_map,List.getElem_idxOf]

structure Entry (V : Type) [LinearOrder V] [Fintype V] where
  domain : Finset V
  point : Point V
  clock : ℚ

structure Buffer (V : Type) [LinearOrder V] [Fintype V] where
  N : ℕ
  error : ℚ
  rows : Array (Entry V)
  size : rows.size = N+1

def Buffer.atTime (t : Buffer V) (i : ℕ) :=
  t.rows[min i t.N]'(by rw [t.size]; exact Nat.lt_succ_of_le (min_le_right ..))

def Buffer.tape (t : Buffer V) : Tape V :=
  ⟨fun i => (t.atTime i).domain,fun i => (t.atTime i).point.read,t.N,
    fun i => (t.atTime i).clock,t.error⟩

def capture (t : Tape V) : Buffer V :=
  let entries (i : Fin (t.N+1)) : Entry V := ⟨t.Y i,point (t.f i),t.clock i⟩
  ⟨t.N,t.error,Array.ofFn entries,by simp⟩

theorem capture_at (t : Tape V) (i : ℕ) :
    (capture t).atTime i =
      ⟨t.Y (min i t.N),point (t.f (min i t.N)),t.clock (min i t.N)⟩ := by
  simp only [capture,Buffer.atTime,Array.getElem_ofFn]

theorem capture_eq {t : Tape V} (h : t.Stopped) : (capture t).tape = t := by
  have y : (capture t).tape.Y = t.Y := by
    funext i
    simp only [Buffer.tape,capture_at,h.dom.clamp]
  have f : (capture t).tape.f = t.f := by
    funext i
    simp only [Buffer.tape,capture_at,h.point.clamp,point_read]
  have c : (capture t).tape.clock = t.clock := by
    funext i
    simp only [Buffer.tape,capture_at,h.clock.clamp]
  change (⟨(capture t).tape.Y,(capture t).tape.f,t.N,(capture t).tape.clock,t.error⟩ : Tape V) = t
  rw [y,f,c]

def Buffer.cells (t : Buffer V) :=
  (t.rows.toList.map fun row => row.point.data.size + row.domain.card + 1).sum

theorem rows_bound (xs : List (Entry V)) :
    (xs.map fun row => row.point.data.size + row.domain.card + 1).sum ≤
      xs.length * ((Fintype.card V)^2 + Fintype.card V + 1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add ih
    rw [a.point.size,length]
    exact Nat.add_le_add_right (Nat.add_le_add_left (card_le_univ a.domain) _) _

theorem cells_bound (t : Buffer V) :
    t.cells ≤ (t.N+1)*((Fintype.card V)^2 + Fintype.card V + 1) := by
  have b := rows_bound t.rows.toList
  rw [Array.length_toList,t.size] at b
  exact b

end Packed
end Polylog.Fund
