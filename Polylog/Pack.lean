import Polylog.Base

namespace Polylog.Anchor

variable {V : Type*}

/-- Keep `v` iff eligible and `R < d w v` for all already-kept `w` (stored newest-first). -/
def pack (d : V → V → ℚ) (R : ℚ) (elig : V → Bool) : List V → List V → List V
  | acc, [] => acc
  | acc, v :: vs =>
    pack d R elig (if (elig v && acc.all fun w => decide (R < d w v)) then v :: acc else acc) vs

def greedyPack (d : V → V → ℚ) (R : ℚ) (elig : V → Bool) (l : List V) : List V :=
  pack d R elig [] l

variable {d : V → V → ℚ} {R : ℚ} {elig : V → Bool}

theorem sub_pack {x : V} (l : List V) : ∀ {acc}, x ∈ acc → x ∈ pack d R elig acc l := by
  induction l with
  | nil => exact fun h => h
  | cons v vs ih => intro acc h; simp only [pack]; exact ih (by split <;> simp [h])

theorem sep_pack (hs : ∀ a b, d a b = d b a) (l : List V) :
    ∀ acc, acc.Pairwise (fun a b => R < d a b) →
      (pack d R elig acc l).Pairwise (fun a b => R < d a b) := by
  induction l with
  | nil => exact fun _ h => h
  | cons v vs ih =>
    intro acc h; simp only [pack]; apply ih
    split
    next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      exact List.Pairwise.cons (fun w hw => by rw [hs v w]; exact hc.2 w hw) h
    next => exact h

theorem cover_pack (h0 : ∀ a, d a a = 0) (hR : 0 ≤ R) (l : List V) :
    ∀ acc, ∀ v ∈ l, elig v = true → ∃ w ∈ pack d R elig acc l, d w v ≤ R := by
  induction l with
  | nil => intro _ v hv; simp at hv
  | cons u vs ih =>
    intro acc v hv he
    simp only [pack]
    rcases List.mem_cons.1 hv with h | hv
    · rw [h] at he ⊢
      split
      next => exact ⟨u, sub_pack vs (by simp), by rw [h0]; exact hR⟩
      next hc =>
        by_contra hne
        apply hc
        simp only [he, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
        intro w hw
        by_contra hle
        exact hne ⟨w, sub_pack vs hw, not_lt.1 hle⟩
    · exact ih _ v hv he

/-- Coverage: every eligible input vertex is within `R` of some kept vertex. -/
theorem greedyPack_cover (h0 : ∀ a, d a a = 0) (hR : 0 ≤ R) (l : List V) :
    ∀ v ∈ l, elig v = true → ∃ w ∈ greedyPack d R elig l, d w v ≤ R :=
  cover_pack h0 hR l []

/-- Separation: kept vertices are pairwise at distance `> R`. -/
theorem greedyPack_sep (hs : ∀ a b, d a b = d b a) (l : List V) :
    (greedyPack d R elig l).Pairwise (fun a b => R < d a b) :=
  sep_pack hs l [] .nil

theorem pack_members {v : V} (l : List V) (acc : List V)
    (h : v ∈ pack d R elig acc l) : v ∈ acc ∨ v ∈ l ∧ elig v = true := by
  induction l generalizing acc with
  | nil => exact .inl h
  | cons u l ih =>
    rw [pack] at h
    rcases ih _ h with h | ⟨hl,he⟩
    · split at h
      next c =>
        rcases List.mem_cons.mp h with rfl|ha
        · exact .inr ⟨List.mem_cons_self ..,(Bool.and_eq_true_iff.mp c).1⟩
        · exact .inl ha
      next => exact .inl h
    · exact .inr ⟨List.mem_cons_of_mem _ hl,he⟩

theorem greedyPack_members {l : List V} {v : V} (h : v ∈ greedyPack d R elig l) :
    v ∈ l ∧ elig v = true :=
  (pack_members l [] h).resolve_left (by simp)

end Polylog.Anchor
