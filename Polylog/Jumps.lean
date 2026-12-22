import Polylog.History

/-! Compact a live epoch. Keep the two endpoint observations and
only times when at least one previously unmarked row becomes marked. -/
namespace Polylog.Motion
open Finset
variable {V A : Type}

def jumps (M : ℕ → Finset V) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => if (M n).card < (M (n+1)).card then insert (n+1) (jumps M n)
      else jumps M n

theorem jump_time (M : ℕ → Finset V) (N : ℕ) :
    ∀ t ∈ jumps M N, t ≤ N := by
  induction N with
  | zero => simp [jumps]
  | succ n ih =>
    intro t ht
    rw [jumps] at ht
    split at ht
    · rcases mem_insert.mp ht with rfl|h
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih _ h)
    · exact Nat.le_succ_of_le (ih _ ht)

theorem jump_count {M : ℕ → Finset V} (mono : Monotone M) (N : ℕ) :
    (jumps M N).card ≤ (M N).card := by
  induction N with
  | zero => simp [jumps]
  | succ n ih =>
    rw [jumps]
    split
    next h => exact (card_insert_le ..).trans ((Nat.succ_le_succ ih).trans h)
    next => exact ih.trans (card_le_card (mono (Nat.le_succ n)))

variable (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ) (b : ℕ) (z : ℚ)

def changes := jumps (fun i => marked T B f i b z)

theorem change_count (n : ℕ) :
    (changes T B f b z n).card ≤ (marked T B f n b z).card :=
  jump_count (M := fun i => marked T B f i b z) (fun _ _ h => marked_grows h) n

theorem first_crossing {v : V} {n : ℕ} (h : v ∈ marked T B f n b z) :
    ∃ t ∈ changes T B f b z n,
      (b:ℚ)*z^2/10000 < ∑ a ∈ B, (f t (v,a)-f 0 (v,a))^2 := by
  induction n with
  | zero =>
    obtain ⟨_,i,hi,lt⟩ := mem_filter.mp h
    have e : i = 0 := by have := mem_range.mp hi; omega
    have nn : 0 ≤ (b:ℚ)*z^2/10000 := by positivity
    exact False.elim ((not_lt_of_ge nn) (by simpa [e] using lt))
  | succ n ih =>
    by_cases earlier : v ∈ marked T B f n b z
    · obtain ⟨i,hi,lt⟩ := ih earlier
      refine ⟨i,?_,lt⟩
      unfold changes at hi ⊢
      rw [jumps]
      split
      · exact mem_insert_of_mem hi
      · exact hi
    · have rise : (marked T B f n b z).card < (marked T B f (n+1) b z).card :=
        card_lt_card ⟨marked_grows (Nat.le_succ _),fun sub => earlier (sub h)⟩
      obtain ⟨mem,i,hi,lt⟩ := mem_filter.mp h
      have eq : i = n+1 := by
        have l := mem_range.mp hi
        by_contra ne
        exact earlier (mem_filter.mpr ⟨mem,i,mem_range.mpr (by omega),lt⟩)
      refine ⟨i,?_,lt⟩
      rw [eq,changes,jumps,ite_eq_left rise]
      exact mem_insert_self ..

def sampleAt (n : ℕ) := tick (changes T B f b z n) n

theorem sample_zero (n : ℕ) : sampleAt T B f b z n 0 = 0 := by simp [sampleAt,tick]
theorem sample_last (n : ℕ) :
    sampleAt T B f b z n ((changes T B f b z n).card + 1) = n := by
  simp [sampleAt,tick]

theorem compressed_marks (n : ℕ) :
    marked T B (f ∘ sampleAt T B f b z n) ((changes T B f b z n).card + 1) b z =
      marked T B f n b z := by
  obtain ⟨_,bound,onto⟩ := tick_facts (changes T B f b z n) (N := n) (jump_time _ n)
  ext v
  constructor
  · intro h
    obtain ⟨mem,i,_,lt⟩ := mem_filter.mp h
    simp only [Function.comp_apply,sample_zero] at lt
    exact mem_filter.mpr ⟨mem,_,mem_range.mpr (Nat.lt_succ_of_le (bound i)),lt⟩
  · intro h
    obtain ⟨i,hi,lt⟩ := first_crossing T B f b z h
    obtain ⟨t,ht,eq⟩ := onto i hi
    refine mem_filter.mpr ⟨(mem_filter.mp h).1,t,mem_range.mpr (by omega),?_⟩
    simp only [Function.comp_apply,sample_zero]
    change sampleAt T B f b z n t = i at eq
    rw [eq]
    exact lt

theorem compress_segment {n L : ℕ} {η : ℚ} {c : ℕ → ℚ} (p : Segment T B f n b z L η c) :
    Segment T B (f ∘ sampleAt T B f b z n) ((changes T B f b z n).card + 1)
      b z L η (c ∘ sampleAt T B f b z n) := by
  obtain ⟨mono,bound,_⟩ := tick_facts (changes T B f b z n) (N := n) (jump_time _ n)
  refine ⟨p.hl,p.hb,p.hz,p.en,p.size,p.small,?_,?_⟩
  · intro i j ij _
    exact p.clock _ _ (mono ij) (bound j)
  · intro i _
    simp only [Function.comp_apply,sample_zero]
    exact p.span _ (bound i)

end Polylog.Motion
