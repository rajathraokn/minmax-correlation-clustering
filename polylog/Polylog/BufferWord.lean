import Polylog.RationalWord

namespace Polylog.Fund.Packed
open Exact Exact.UnitBox Finset
variable {V : Type} [LinearOrder V] [Fintype V] {k : ℕ}

def mask (s : Finset V) : Word :=
  (univ : Finset V).sort.map (fun v => decide (v ∈ s))

def entryWord (row : Entry V) : Word :=
  pair (mask row.domain) (pair (rational row.clock) (arrayWord row.point.data))

def entryLimit (n k : ℕ) :=
  2*n+1 + (2*(3*k+6)+1+arrayLimit (n^2) k)

theorem entry_length {t : Tape V} (h : t.Bounded k) (i : ℕ) :
    (entryWord ⟨t.Y i,point (t.f i),t.clock i⟩).length ≤ entryLimit (Fintype.card V) k := by
  have x := mapped_length (pairs V) (t.f i) (h.point i)
  rw [length] at x
  have y := rational_length (h.price i)
  simp only [entryWord,entryLimit,point,mask,pair_length,List.length_map,length_sort,card_univ]
  exact Nat.add_le_add (le_refl _) (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 y) _) x)

def bufferWord (t : Buffer V) :=
  pair (rational t.error) (fields (t.rows.toList.map entryWord))

def bufferLimit (n l k : ℕ) :=
  2*(3*k+6)+1+(l+1)*(2*entryLimit n k+2)

theorem buffer_length {t : Tape V} (h : t.Bounded k) {l : ℕ} (time : t.N ≤ l) :
    (bufferWord (capture t)).length ≤ bufferLimit (Fintype.card V) l k := by
  let row (i : Fin (t.N+1)) : Entry V := ⟨t.Y i,point (t.f i),t.clock i⟩
  have sz := fields_length (L := entryLimit (Fintype.card V) k)
    ((List.ofFn row).map entryWord) (by
      intro w m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mv
      exact entry_length h _)
  rw [List.length_map,List.length_ofFn] at sz
  simp only [bufferWord,bufferLimit,capture,Array.toList_ofFn,pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (rational_length h.error)) _) (sz.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ time)))

end Polylog.Fund.Packed
