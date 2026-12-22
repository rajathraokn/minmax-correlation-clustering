import Polylog.ElectRun

/-! The local representative is needed only for a lower hit on a globally live point in the current child. Every other point, including points outside the current set, is handled by direct comparisons. -/

namespace Polylog.Exact.WindowLogic
open Windows Finset

section
variable {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (rep : I × ℕ → V → V)

def middle (a : I × ℕ) (v : V) :=
  decide (W.y a.1 v < W.left a + 3*W.width/2)

def allow (cached : I × ℕ → V → Bool) (v : V) (a : I × ℕ) :=
  decide (W.y a.1 v < W.left a + 3*W.width) &&
    (decide (W.y a.1 v < W.left a) || if v ∈ Z then cached a v else middle W a v)

theorem one_scan (cached : I × ℕ → V → Bool)
    (ok : ∀ a ∈ w, ∀ v ∈ P.child W w Z a, cached a v = middle W a (rep a v))
    (v : V) (free : P.free v = true) :
    W.peel w (P.localize W w Z rep) v = w.all (allow W Z cached v) := by
  by_cases live : W.live w v = true
  · have high : ∀ a ∈ w, W.y a.1 v < W.left a + 3*W.width := by
      simpa [Windows.live] using live
    rw [Windows.peel,live,Bool.true_and,Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    refine forall₂_congr fun a ha => ?_
    by_cases low : W.y a.1 v < W.left a
    · simp [Windows.pass,allow,low,high a ha]
    have hit : W.member w v a = true := by
      simp [Windows.member,live,le_of_not_gt low]
    by_cases inside : v ∈ Z
    · have h : v ∈ P.child W w Z a := mem_filter.mpr ⟨inside,free,hit⟩
      simp [Windows.pass,allow,Pivot.localize,low,high a ha,inside,h,ok a ha v h,middle]
    · have h : v ∉ P.child W w Z a := fun e => inside (mem_filter.mp e).1
      simp [Windows.pass,allow,Pivot.localize,low,high a ha,inside,h,middle]
  · have dead : W.live w v = false := by simpa using live
    rw [Windows.peel,dead,Bool.false_and]
    symm
    rw [Bool.eq_false_iff]
    intro all
    apply live
    apply List.all_eq_true.mpr
    intro a ha
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all a ha)).1
end

/-! Branch once on mode and radius. The cached row test has no precondition away from its child domain. -/

section
variable {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (rep : I × ℕ → V → V)

def result (cached : I × ℕ → V → Bool) (v : V) :=
  if P.rad v < P.r/4 then
    match P.mode v with
    | .inside => true
    | .outside => false
    | .free => w.all (allow W Z cached v)
  else false

theorem side_eq (cached : I × ℕ → V → Bool)
    (ok : ∀ a ∈ w, ∀ v ∈ P.child W w Z a, cached a v = middle W a (rep a v)) :
    P.side W w Z rep = result P W w Z cached := by
  funext v
  change (if P.rad v < P.r/4 then
    match P.mode v with
    | .inside => true
    | .outside => false
    | .free => W.peel w (P.localize W w Z rep) v
    else false) = _
  rw [result]
  by_cases near : P.rad v < P.r/4
  · simp only [ite_eq_left near]
    cases mode : P.mode v with
    | inside => rfl
    | outside => rfl
    | free =>
      exact one_scan P W w Z rep cached ok v (by simp [Pivot.free,near,mode])
  · simp [near]
end

/-! The final accounting needs the number of lower hits and two universal tests. A row outside the start array always passes the rank test. No validity assumption or credit invariant is needed. -/

section
variable {V I : Type} (W : Windows V I) (w : List (I × ℕ)) (v : V)

def lowerHits := w.filter (fun a => decide (W.left a ≤ W.y a.1 v))

def passed (a : I × ℕ) :=
  decide (W.count ≤ a.2) || decide (W.y a.1 v < W.left a)

theorem passed_eq (a : I × ℕ) : passed W v a = decide (W.rank a.1 v ≤ a.2) := by
  by_cases h : a.2 < W.count
  · apply Bool.eq_iff_iff.mpr
    rw [passed,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    simp [not_le_of_gt h,Windows.left,W.rank_le a.1 v h]
  · have le := le_of_not_gt h
    have size : W.rank a.1 v ≤ W.count := by
      unfold Windows.rank
      exact (card_filter_le _ _).trans_eq (card_range _)
    simp [passed,le,size.trans le]

theorem member_count :
    (w.filter (W.member w v)).length =
      if W.live w v then (lowerHits W w v).length else 0 := by
  unfold Windows.member lowerHits
  cases h : W.live w v <;> simp

theorem pass_count :
    passCount W.rank v w = if w.all (passed W v) then 1 else 0 := by
  have eq : passed W v = fun a => decide (W.rank a.1 v ≤ a.2) := funext (passed_eq W v)
  rw [eq]
  rfl

variable [DecidableEq V] (S : Finset V) (B : Ledger V)

theorem post_eq :
    ((B.post S W w).entries v,(B.post S W w).payments v) =
      if v ∈ S then
        (B.entries v + if W.live w v then (lowerHits W w v).length else 0,
         B.payments v + if w.all (passed W v) then 1 else 0)
      else (B.entries v,B.payments v) := by
  by_cases hv : v ∈ S <;> simp [Ledger.post,hv,member_count,pass_count]
end

end Polylog.Exact.WindowLogic
