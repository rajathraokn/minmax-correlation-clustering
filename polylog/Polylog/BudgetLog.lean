import Polylog.Budget

/-! Record the sequence of budget calls while evaluating each test
once. The upper endpoint is included even if it is rejected. -/
namespace Polylog.Budget
variable {X V : Type} (test : ℕ → Option X)

def searchLog : ℕ → ℕ → ℕ → X → (ℕ × X) × List ℕ
  | 0, _, hi, x => ((hi,x),[])
  | n+1, lo, hi, x =>
    if lo < hi then
      let mid := (lo+hi)/2
      let next := match test mid with
        | none => searchLog n (mid+1) hi x
        | some y => searchLog n lo mid y
      (next.1,mid::next.2)
    else ((hi,x),[])

theorem searchLog_spec (n lo hi : ℕ) (x : X) :
    let z := searchLog test n lo hi x
    z.1 = search test n lo hi x ∧ z.2.length ≤ n ∧ ∀ j ∈ z.2, j ≤ hi := by
  induction n generalizing lo hi x with
  | zero => simp [searchLog,search]
  | succ n ih =>
    rw [searchLog,search]
    split
    next lt =>
      let mid := (lo+hi)/2
      have le : mid ≤ hi := by unfold mid; omega
      dsimp only
      cases r : test ((lo+hi)/2) with
      | none =>
        obtain ⟨eq,len,mem⟩ := ih (mid+1) hi x
        refine ⟨eq,Nat.succ_le_succ len,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · exact le
        · exact mem j h
      | some y =>
        obtain ⟨eq,len,mem⟩ := ih lo mid y
        refine ⟨eq,Nat.succ_le_succ len,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · exact le
        · exact (mem j h).trans le
    next => simp

variable (f : ℕ → Option (V → ℕ))

def runLog (hi : ℕ) :=
  match f hi with
  | none => (none,[hi])
  | some x =>
    let z := searchLog f (Nat.clog 2 (hi+1)) 0 hi x
    (some z.1.2,hi::z.2)

theorem runLog_spec (hi : ℕ) :
    let z := runLog f hi
    z.1 = run f hi ∧ z.2.length ≤ Nat.clog 2 (hi+1)+1 ∧ ∀ j ∈ z.2, j ≤ hi := by
  unfold runLog run
  cases h : f hi with
  | none => simp
  | some x =>
    obtain ⟨eq,len,mem⟩ := searchLog_spec f (Nat.clog 2 (hi+1)) 0 hi x
    refine ⟨congrArg (fun t => some t.2) eq,Nat.succ_le_succ len,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact le_rfl
    · exact mem j m

end Polylog.Budget
