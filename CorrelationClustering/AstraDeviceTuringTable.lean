import CorrelationClustering.AstraDeviceTuringHalt

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def tmTick {Q : Type} [Fintype Q] (p : Table Q) (x : Option (TMCell Q)) :=
  x.bind (Turing.TM2.step (tmCode p))

theorem turing_run {Q : Type} [Fintype Q] (p : Table Q) (x y : Config Q)
    (s : TMView) (i : ℕ) (h : Stops p x y i) :
    (tmTick p)^[i+1] (some (tmLive x s)) =
      some (⟨none,tmBlank,tmStacks y.2⟩ : TMCell Q) := by
  induction i generalizing x s with
  | zero =>
    have e := h.1
    rw [drive,Option.some.injEq] at e
    subst x
    exact turing_halt p y s h.2
  | succ i ih =>
    have g := h.1
    rw [drive] at g
    cases e : step p x with
    | none => simp [e] at g
    | some u =>
      rw [e] at g
      have a : tmTick p (some (tmLive x s)) = some (tmLive u (tmTops x.2)) :=
        turing_step p x u s e
      rw [Function.iterate_succ_apply,a]
      exact ih u _ ⟨g,h.2⟩

abbrev tmTable {Q : Type} [Fintype Q] (p : Table Q) (q : Q) : Turing.FinTM2 where
  K := Jack
  k₀ := .three
  k₁ := .four
  Γ _ := Bool
  Λ := Q
  main := q
  σ := TMView
  initialState := tmBlank
  m := tmCode p

theorem turing_input {Q : Type} [Fintype Q] (p : Table Q) (q : Q) (x : Tape) :
    Turing.initList (tmTable p q) x = tmLive (q,[],[],x,[]) tmBlank := by
  unfold Turing.initList tmLive
  congr 1
  funext j
  change Jack at j
  cases j <;> rfl

theorem turing_output {Q : Type} [Fintype Q] (p : Table Q) (q : Q) (y : Tape) :
    Turing.haltList (tmTable p q) y =
      (⟨none,tmBlank,tmStacks ([],[],[],y)⟩ : TMCell Q) := by
  unfold Turing.haltList
  congr 1
  funext j
  change Jack at j
  cases j <;> rfl

theorem turing_table {Q : Type} [Fintype Q] {p : Table Q} {q r : Q}
    {x y : Tape} {i m : ℕ} (h : Stops p (q,[],[],x,[]) (r,[],[],[],y) i) (hi : i+1 ≤ m) :
    Nonempty (Turing.TM2OutputsInTime (tmTable p q) x (some y) m) := by
  refine ⟨⟨⟨i+1,?_⟩,hi⟩⟩
  change (tmTick p)^[i+1] (some (Turing.initList (tmTable p q) x)) =
    some (Turing.haltList (tmTable p q) y)
  rw [turing_input,turing_output]
  exact turing_run p _ _ tmBlank i h

#print axioms turing_run
#print axioms turing_input
#print axioms turing_output
#print axioms turing_table
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
