import Polylog.Size

/-! Bound columns by the number of occurrences. Repeated variables
cost at most one column each, even if a coefficient cancels. -/
namespace Polylog.Shared.LP
open Finset
variable {V I : Type}

namespace Aff
def width (f : Aff V) := f.terms.length

@[simp] theorem w_lit (q : ℚ) : (lit (V := V) q).width = 0 := rfl
@[simp] theorem w_mass (i : ℕ) : (mass (V := V) i).width = 1 := rfl
@[simp] theorem w_entry (i : ℕ) (u v : V) : (entry i u v).width = 1 := rfl
@[simp] theorem w_add (f g : Aff V) : (f.add g).width = f.width + g.width :=
  List.length_append
@[simp] theorem w_times (a : ℚ) (f : Aff V) : (times a f).width = f.width :=
  List.length_map _
@[simp] theorem w_sub (f g : Aff V) : (f.sub g).width = f.width + g.width := by
  rw [sub,w_add,w_times]
@[simp] theorem w_move (g : ℕ → ℕ) (f : Aff V) : (f.move g).width = f.width :=
  List.length_map _

theorem w_collect (f : V → Aff V) (l : List V) :
    (collect f l).width = (l.map fun i => (f i).width).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [collect,w_add,List.map_cons,List.sum_cons,ih]

variable [LinearOrder V]

@[simp] theorem w_total (S : Finset V) (f : V → Aff V) :
    (total S f).width = ∑ a ∈ S, (f a).width := by
  rw [total,w_collect,← List.sum_toFinset _ (S.sort_nodup (· ≤ ·)),sort_toFinset]

@[simp] theorem w_average (i : ℕ) (A D : Finset V) :
    (average i A D).width = A.card*D.card := by
  simp only [average,w_times,w_total,w_entry,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

end Aff

def Short (n : ℕ) (L : Rows V) := ∀ f ∈ L, f.width ≤ n

namespace Short
variable {n k : ℕ} {L R : Rows V}

theorem weaken (h : Short n L) (le : n ≤ k) : Short k L :=
  fun f hf => (h f hf).trans le

theorem append (a : Short n L) (b : Short n R) : Short n (L ++ R) :=
  fun f hf => (List.mem_append.mp hf).elim (a f) (b f)

theorem flat {l : List I} {f : I → Rows V} (h : ∀ i, Short n (f i)) :
    Short n (l.flatMap f) := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  exact h i g hi

theorem moved (g : ℕ → ℕ) (h : Short n L) : Short n (move g L) := by
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  simpa only [Aff.w_move] using h x hx

theorem all [LinearOrder V] {S : Finset V} {f : V → Rows V}
    (h : ∀ i, Short n (f i)) : Short n (each S f) := flat h

theorem le {a b : Aff V} (h : a.width + b.width ≤ n) : Short n (leRow a b) := by
  intro x hx
  obtain rfl : x = a.sub b := List.mem_singleton.mp hx
  rw [Aff.w_sub]
  exact h

theorem eq {a b : Aff V} (h : a.width + b.width ≤ n) : Short n (eqRow a b) :=
  append (le h) (le (by rw [Nat.add_comm]; exact h))

theorem support [DecidableEq V] (h : Short n L) : (columns L).card ≤ L.length*n := by
  unfold columns
  apply (List.toFinset_card_le _).trans
  induction L with
  | nil => simp
  | cons f l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
      Nat.add_comm]
    exact Nat.add_le_add (ih (fun g hg => h _ (List.mem_cons_of_mem _ hg)))
      (h _ (List.mem_cons_self ..))

end Short

def allowanceRows (n : ℕ) := 6 + 2*n + 3*n^2

end Polylog.Shared.LP
