import Polylog.Net

/-! Compile once into consecutive numbered blocks. Each block contains
one absolute mass and one matrix. Two kinds of local rows suffice:
a basic budgeted metric and a link to a single parent block. -/
namespace Polylog.Shared
variable {V : Type}

structure Block (V : Type) where
  m : ℚ
  x : Matrix V

abbrev Memory (V : Type) := ℕ → Block V

inductive Clause (V : Type)
  | base (i : ℕ) (Y : Finset V)
  | edge (i j : ℕ) (q : Query V)

namespace Clause
variable (G : Graph V) (B : ℚ) (z : Memory V)

def eval : Clause V → Prop
  | .base i Y => Basic G B Y (z i).m (z i).x
  | .edge i j q =>
    0 ≤ (z j).m ∧ (z j).m ≤ (z i).m ∧ q.score (z i).x ≤ (z j).m ∧
      (∀ u v, (z j).x u v ≤ (z i).x u v) ∧ q.distinguished (z j).m (z j).x

def holds (L : List (Clause V)) := ∀ t ∈ L, eval G B z t

def inside (k : ℕ) : Clause V → Prop
  | .base i _ => i < k
  | .edge i j _ => i < k ∧ j < k

variable {G B z}
theorem stable {k : ℕ} {a : Clause V} {w : Memory V} (lo : a.inside k)
    (same : ∀ i < k, w i = z i) (h : a.eval G B z) : a.eval G B w := by
  cases a with
  | base i Y =>
    rw [eval,same i lo]
    exact h
  | edge i j q =>
    rw [eval,same i lo.1,same j lo.2]
    exact h

end Clause

namespace Net
open Clause
def emit (Y : Finset V) (i start : ℕ) : Net V → List (Clause V)
  | .empty => [.base i Y]
  | .join old q Z child =>
    let j := start + old.size
    emit Y i start old ++ .edge i j q :: emit Z j (j+1) child

variable {Y : Finset V} {T : Net V} {i start : ℕ}
    {G : Graph V} {B : ℚ} {z : Memory V}

theorem length (Y : Finset V) (T : Net V) (i start : ℕ) :
    (T.emit Y i start).length = 2*T.size + 1 := by
  induction T generalizing Y i start with
  | empty => rfl
  | join old q Z child ih ic =>
    simp only [emit,List.length_append,List.length_cons,ih,ic,size]
    omega

theorem bounded (below : i < start) :
    ∀ a ∈ T.emit Y i start, a.inside (start+T.size) := by
  induction T generalizing Y i start with
  | empty =>
    simp only [emit,List.forall_mem_singleton,size,inside,Nat.add_zero]
    exact below
  | join old q Z child ih ic =>
    intro a ha
    rw [emit] at ha
    rw [size]
    rcases List.mem_append.mp ha with m|m
    · have h := ih (Y := Y) below a m
      cases a <;> simp only [inside] at * <;> omega
    · rcases List.mem_cons.mp m with rfl|m
      · change i < _ ∧ start+old.size < _
        omega
      · have h := ic (Y := Z) (Nat.lt_succ_self (start+old.size)) a m
        rw [show start+(old.size+child.size+1) = start+old.size+1+child.size by omega]
        exact h

theorem sound (h : holds G B z (T.emit Y i start)) :
    T.model G B Y (z i).m (z i).x := by
  induction T generalizing Y i start with
  | empty => exact h (.base i Y) (by simp [emit])
  | join old q Z child ih ic =>
    let j := start+old.size
    have link : eval G B z (.edge i j q) := h _ (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
    exact ⟨ih (start := start) (fun a ha => h a (List.mem_append.mpr (Or.inl ha))),
      (z j).m,(z j).x,link.1,link.2.1,link.2.2.1,link.2.2.2.1,link.2.2.2.2,
      ic (start := j+1) (fun a ha => h a (List.mem_append.mpr
        (Or.inr (List.mem_cons_of_mem _ ha))))⟩

theorem complete (below : i < start) (h : T.model G B Y (z i).m (z i).x) :
    ∃ w : Memory V, (∀ a < start, w a = z a) ∧ holds G B w (T.emit Y i start) := by
  induction T generalizing Y i start z with
  | empty =>
    refine ⟨z,fun _ _ => rfl,?_⟩
    simp only [holds,emit,List.forall_mem_singleton]
    exact h
  | join old q Z child ih ic =>
    obtain ⟨left,m,x,nn,le,sc,link,sep,right⟩ := h
    obtain ⟨w,init,ok⟩ := ih below left
    let j := start+old.size
    let v := Function.update w j (⟨m,x⟩ : Block V)
    have atJ : v j = ⟨m,x⟩ := Function.update_self ..
    have valid : child.model G B Z (v j).m (v j).x := by rw [atJ]; exact right
    obtain ⟨w',keep,good⟩ := ic (Nat.lt_succ_self j) valid
    have prior (a : ℕ) (ha : a < j) : w' a = w a := by
      rw [keep a (by omega)]
      exact Function.update_of_ne ha.ne _ _
    have same (a : ℕ) (ha : a < start) : w' a = z a :=
      (prior a (ha.trans_le (Nat.le_add_right ..))).trans (init a ha)
    refine ⟨w',same,?_⟩
    intro a ha
    rw [emit] at ha
    rcases List.mem_append.mp ha with l|r
    · exact stable (bounded below _ l) prior (ok a l)
    · rcases List.mem_cons.mp r with rfl|r
      · have aj : w' j = ⟨m,x⟩ := (keep j (Nat.lt_succ_self j)).trans atJ
        change eval G B w' (.edge i j q)
        rw [eval,same i below,aj]
        exact ⟨nn,le,sc,link,sep⟩
      · exact good a r

theorem flatten {K : System V} {n : ℕ} (h : Built G B Y K n) :
    ∃ L : List (Clause V), L.length = 2*n+1 ∧ (∀ t ∈ L, t.inside (n+1)) ∧
      ∀ m x, K m x ↔ ∃ z : Memory V, z 0 = ⟨m,x⟩ ∧ holds G B z L := by
  obtain ⟨W,sz,rfl⟩ := h.net
  subst n
  refine ⟨W.emit Y 0 1,length ..,?_,?_⟩
  · rw [Nat.add_comm W.size 1]
    exact bounded (by decide)
  · intro m x
    constructor
    · intro h
      let z : Memory V := fun _ => ⟨m,x⟩
      obtain ⟨w,init,ok⟩ := complete (z := z) (i := 0) (start := 1) (by decide) h
      exact ⟨w,init 0 (by decide),ok⟩
    · rintro ⟨z,head,ok⟩
      have valid := sound ok
      rw [head] at valid
      exact valid

end Net
end Polylog.Shared
