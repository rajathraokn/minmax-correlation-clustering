import CorrelationClustering.AstraDeviceGatherCall

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

variable {α : Type}

/-- Read calls in reverse order, keeping the caller's three suffixes intact.
The second stack begins with the terminator of the empty output list. -/
def gatherFeed (s : α → Four Tape) (k : α → Bool) : List α → Tape → Tape → Tape → Four Tape
  | [], x, z, u => (x,[false],z,u)
  | c::cs, x, z, u =>
    let w := gatherArgs (s c) (k c) x [false] z u
    gatherFeed s k cs w.1 w.2.2.1 w.2.2.2

theorem gather_list (s : α → Four Tape) (k : α → Bool) (a b : α → Tape) (r : Q)
    (i : α → ℕ) (h : ∀ c, Stops p (q,s c) (r,a c,b c,[],[]) (i c))
    (cs : List α) (x z u : Tape) :
    let rows := (cs.filter k).map fun c => a c ++ b c
    let time := (cs.map fun c => gatherCost (s c) (i c) (a c) (b c)).sum
    drive (gather p q) time (.inr .next,gatherFeed s k cs x z u) =
      some (.inr .next,x,framed id rows,z,u) := by
  induction cs generalizing x z u with
  | nil => rfl
  | cons c cs ih =>
    let w := gatherArgs (s c) (k c) x [false] z u
    have first := ih w.1 w.2.2.1 w.2.2.2
    let t := framed id ((cs.filter k).map fun d => a d ++ b d)
    have last := gather_call p q (h c) (k c) x t z u
    dsimp only [List.map_cons,List.sum_cons,gatherFeed]
    rw [Nat.add_comm,drive_join _ first]
    cases e : k c <;> simp only [w,gatherArgs,List.filter_cons,e,Bool.false_eq_true,if_false,if_true,
      List.map_cons,framed,id] at last ⊢ <;> exact last

#print axioms gather_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev RecordPC := Sum (Sum PackPC ReadChildPC) EndPC
def recordStart : RecordPC := .inl (.inl (.inl (.inl .start)))
def active := gather recordEntry recordStart

def feedArgs (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :=
  (recordInput p U c tab).2

def activeFeed (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) :=
  gatherFeed (feedArgs p U tab) (fun c => decide (c ∈ p.2)) (List.finRange n)

def activeCost (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (i : Fin n → ℕ) (c : Fin n) :=
  let v := sourceValue (entryKeys p U tab).val c
  gatherCost (feedArgs p U tab c) (i c) (wordBits v.1) (wordBits (some v.2))

theorem active_list (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (i : Fin n → ℕ) (h : ∀ c, RecordTrace p U c tab (i c)) (x z u : Tape) :
    drive active ((List.finRange n).map (activeCost p U tab i)).sum
      (.inr .next,activeFeed p U tab x z u) =
      some (.inr .next,x,markTape p.2 (entryKeys p U tab),z,u) := by
  let key := sourceValue (entryKeys p U tab).val
  let a := fun c => wordBits (key c).1
  let b := fun c => wordBits (some (key c).2)
  have f (c) : Stops recordEntry (recordStart,feedArgs p U tab c)
      (.inr .done,a c,b c,[],[]) (i c) := by
    unfold a b key
    rw [entry_keys]
    exact h c
  have g := gather_list recordEntry recordStart (feedArgs p U tab)
    (fun c => decide (c ∈ p.2)) a b _ i f (List.finRange n) x z u
  simp only [markTape,markRows,List.map_map]
  exact g

#print axioms active_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def ActiveTrace (p : GridPass n) (U : Finset (Fin n))
    (tab : RetainTable n) (j : ℕ) :=
  Stops active (.inr .next,activeFeed p U tab [] [] [])
    (.inr .next,[],markTape p.2 (entryKeys p U tab),[],[]) j

theorem active_run (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (i : Fin n → ℕ) (h : ∀ c, RecordTrace p U c tab (i c)) :
    ActiveTrace p U tab ((List.finRange n).map (activeCost p U tab i)).sum := by
  exact ⟨active_list p U tab i h [] [] [],rfl⟩

#print axioms active_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
