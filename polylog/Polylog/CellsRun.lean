import Polylog.RespRun

/-! It suffices to bound the encodings of legitimate jobs and answers separately, even for suspended frames. A parent evaluated after delivery contains one extra answer. -/

namespace Polylog.Fund.Dialogue

section
variable {J A : Type} {F : J → Read J A A} {legal : J → A → Prop}

theorem History.replies {j : J} {l : List A} (h : History F legal j l) :
    ∀ a ∈ l, ∃ k, legal k a := by
  induction h with
  | nil => simp
  | snoc _ _ ok ih =>
    intro a ha
    rcases List.mem_append.mp ha with m|m
    · exact ih a m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨_,ok⟩

def Fits (legal : J → A → Prop) (p : Frame J A) :=
  (∃ x, legal p.1 x) ∧ ∀ a ∈ p.2, ∃ k, legal k a

def stack : State J A → List (Frame J A)
  | .inl _ => []
  | .inr l => l

theorem pending_fit {a : A} {l : List (Frame J A)}
    (ok : ∀ p ∈ stack (deliver a l), Fits legal p) :
    ∀ p ∈ l, Fits legal p := by
  cases l with
  | nil => simp
  | cons q l =>
    rcases q with ⟨j,h⟩
    change ∀ p ∈ (j,h ++ [a])::l, Fits legal p at ok
    intro p hp
    rcases List.mem_cons.mp hp with rfl|m
    · have hq := ok _ List.mem_cons_self
      exact ⟨hq.1,fun x hx => hq.2 x (List.mem_append_left _ hx)⟩
    · exact ok p (List.mem_cons_of_mem _ m)

theorem Ready.fits {s : State J A} {z : A} {n : ℕ} (p : Ready F legal s z n) :
    ∀ q ∈ stack s, Fits legal q := by
  induction p with
  | last => simp [stack]
  | frame ok prev _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · exact ⟨⟨_,ok⟩,prev.replies⟩
    · exact pending_fit ih _ m
end

/-! Count the number of frames and the total length of their reply lists together. Every push increases this count by one and every return increases it by at most zero. -/

section
variable {J A : Type}

def cells (s : State J A) := (stack s).length + ((stack s).map fun p => p.2.length).sum

theorem cells_tick (F : J → Read J A A) (s : State J A) : cells (tick F s) ≤ cells s + 1 := by
  rcases s with a | (_|⟨⟨j,h⟩,l⟩)
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  rw [tick]
  cases hit : F j h with
  | error k =>
    simp only [cells,stack,List.length_cons,List.map_cons,List.sum_cons,List.length_nil]
    omega
  | ok r =>
    rcases r with ⟨a,t⟩
    rcases l with _|⟨⟨k,g⟩,r⟩ <;>
      simp [cells,deliver,stack]
    omega

theorem cells_run (F : J → Read J A A) (j : J) (i : ℕ) :
    cells ((tick F)^[i] (start j)) ≤ 1+i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (cells_tick F _).trans (Nat.succ_le_succ ih)
end

end Polylog.Fund.Dialogue
