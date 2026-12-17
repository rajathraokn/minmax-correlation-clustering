import CorrelationClustering.AstraHistoryAccess

namespace CorrelationClustering.Astra.Exec.Bits.History
variable {w : ℕ} {σ : Type*}

/-- The controller can choose its next address using every prior reply. -/
abbrev Controller (w : ℕ) (σ : Type*) := σ → Option (Request w × (Bool → σ))

def ideal (step : Controller w σ) : ℕ → σ → Image w → σ × Image w
  | 0, s, m => (s,m)
  | k+1, s, m =>
    match step s with
    | none => (s,m)
    | some (q,next) =>
      let a := respond m q
      ideal step k (next a.1) a.2

def simulate (step : Controller w σ) : ℕ → σ → Tape → (σ × Tape) × ℕ
  | 0, s, h => ((s,h),1)
  | k+1, s, h =>
    match step s with
    | none => ((s,h),1)
    | some (q,next) =>
      let a := access h q
      let z := simulate step k (next a.1.1) a.1.2
      (z.1,z.2+a.2+1)

/-- This fee covers memory traffic and dispatch, excluding the computation
performed inside the controller and its continuations. -/
theorem simulate_spec (step : Controller w σ) (k : ℕ) (s : σ) {m : Image w} {h : Tape}
    (ok : Holds m h) {limit : ℕ} (room : h.length+k*(w+1) ≤ limit) :
    let a := ideal step k s m
    let z := simulate step k s h
    z.1.1 = a.1 ∧ Holds a.2 z.1.2 ∧ z.1.2.length ≤ limit ∧ z.2 ≤ k*(limit+w+3)+1 := by
  induction k generalizing s m h with
  | zero =>
    simp only [ideal,simulate,zero_mul,add_zero] at *
    exact ⟨trivial,ok,room,le_rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul] at room
    dsimp only
    rw [simulate,ideal,Nat.succ_mul]
    cases e : step s with
    | none => exact ⟨rfl,ok,by dsimp; omega,by dsimp; omega⟩
    | some p =>
      obtain ⟨eq,a,len,cost⟩ := access_spec ok p.1
      obtain ⟨same,b,size,total⟩ := ih (p.2 (respond m p.1).1) a (by omega)
      simp only [eq]
      exact ⟨same,b,size,by omega⟩

def fee (w k : ℕ) := k*(k*(w+1)+w+3)+1

theorem blank_spec (step : Controller w σ) (k : ℕ) (s : σ) :
    let a := ideal step k s (fun _ => false)
    let z := simulate step k s []
    z.1.1 = a.1 ∧ Holds a.2 z.1.2 ∧ z.1.2.length ≤ k*(w+1) ∧ z.2 ≤ fee w k :=
  simulate_spec step k s blank (by simp)

#print axioms simulate_spec
#print axioms blank_spec
end CorrelationClustering.Astra.Exec.Bits.History
