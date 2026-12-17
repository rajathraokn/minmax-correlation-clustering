import CorrelationClustering.AstraDeviceRingCuts

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def ringBill (n : ℕ) (cs : List ℕ) (zs : List Tape) :=
  ((cs.zip zs).map fun a => a.1 + suffixFee n a.2.length + passBudget n).sum

theorem bill_split (cs : List ℕ) (zs : List Tape) (len : cs.length = zs.length) :
    ringBill n cs zs = cs.sum + suffixFee n (zs.map List.length).sum + cs.length*passBudget n := by
  induction cs generalizing zs with
  | nil =>
    have h : zs = [] := List.length_eq_zero_iff.mp len.symm
    subst zs
    simp [ringBill,suffixFee]
  | cons c cs ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      have h := ih zs (by simpa using len)
      rw [show ringBill n (c::cs) (z::zs) =
        c + suffixFee n z.length + passBudget n + ringBill n cs zs from rfl,h]
      simp only [List.sum_cons,List.length_cons,List.map_cons,suffixFee]
      ring

theorem bill_count (cs : List ℕ) (cap : ∀ c ∈ cs, passBudget n ≤ c) :
    cs.length*passBudget n ≤ cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (cap c (by simp)) (ih fun d hd => cap d (List.mem_cons_of_mem _ hd))

def startCuts (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  ringCuts xs B p.1 r xs.toFinset 1 p.2 read

def dispatchCuts [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => []
  | some a =>
    if n = 0 then [] else if a.B = 0 then [] else startCuts a.B r a.read

theorem dispatch_cuts [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :
    let cs := dispatchCuts db r h
    cs.sum = dispatchSlice db r h ∧ cs.length*passBudget n ≤ cs.sum := by
  dsimp only [dispatchCuts,dispatchSlice]
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hn,hz,if_false,startCuts,startSlice,List.length_finRange]
    refine ⟨cuts_sum _ _ _ _ _ _ _ _,bill_count _ (cut_floor _ _ _ ?_ _ _ _ _)⟩
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _

def runCuts (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchCuts n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem run_bill (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r)
    (zs : List Tape) (len : (runCuts G r).length = zs.length) :
    ringBill n (runCuts G r) zs ≤
      2*sliceConstant*(binaryWork G r)^2 + suffixFee n (zs.map List.length).sum := by
  rw [bill_split _ _ len]
  have h : (runCuts G r).sum = runSlice G r ∧
      (runCuts G r).length*passBudget n ≤ (runCuts G r).sum :=
    @dispatch_cuts n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  have := run_slice G hn hr
  rw [Nat.mul_assoc]
  omega

#print axioms bill_split
#print axioms bill_count
#print axioms dispatch_cuts
#print axioms run_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
