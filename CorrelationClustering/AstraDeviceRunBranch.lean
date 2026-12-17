import CorrelationClustering.AstraDeviceRunHeavy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def clearChild : Table Bool
  | false,_ => some (true,.pop,.pop,.pop,.stay)
  | true,_ => none

set_option synthInstance.maxSize 1536 in
def runBranch := optionalCall (seqTable runHeavy clearChild (fun _ => false))

set_option synthInstance.maxSize 1536 in
def branchEntry {C : Type} (flag : Bool) : Option ((UnrollPC ⊕ C) ⊕ Bool) :=
  if flag then some (.inl (.inl .beginLoad)) else none

def parentNext (read : Query (Fin n)) (B r Z : ℕ) : RetainResume n := fun A qs tree =>
  let xs := List.finRange n
  let k := (startWord n r).1.1
  let d := fun a b => ((meterMatrix xs read).1 a b).1
  let l := qs.toFinset.card
  retainExecute (List.nodup_finRange n) B k 1 A l (scaleWord k Z).1.2.2
    (Mix.prepare xs read d tree l).1

def branchArg (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let l := (enumerate xs Q).toFinset.card
  let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
  let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
  if 1 < Q.card then
    (jobTape (heavyInput src H B r l scale),56*heavyLimit src r scale+9)
  else ([],0)

set_option synthInstance.maxSize 1536 in
set_option maxHeartbeats 3200000 in
theorem run_branch (hn : 0 < n) (read : Query (Fin n)) (Q H : Finset (Fin n))
    (B r Z : ℕ) (a t z : Tape) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let arg := branchArg read Q H B r Z
    let g := (retainBranch xs get H Q (parentNext read B r Z)).1
    let flag := decide (1 < Q.card)
    ∃ i ≤ arg.2, ∃ c, Stops runBranch (branchEntry flag,a,t,z,false::arg.1)
        (c,a,t,z,protect (returned flag (sourceValue g.val) xs []) []) i ∧ Option.isSome c = flag := by
  intro xs get arg g flag
  by_cases large : 1 < Q.card
  · let l := (enumerate xs Q).toFinset.card
    let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
    let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
    let out := (retainExecute (List.nodup_finRange n) B (startWord n r).1.1 1 H l scale src).1
    let v := protect (writtenIds (xs.map (sourceValue out.val)) []) []
    obtain ⟨i,hi,h⟩ := run_heavy hn src H B r l scale a t z
    have last : Stops clearChild (false,false::a,false::t,false::z,v) (true,a,t,z,v) 1 :=
      ⟨rfl,rfl⟩
    have run := optional_stops (seq_stops (q := clearChild) (fun _ => false) h last)
    unfold flag arg g branchArg retainBranch
    rw [if_pos large,if_pos large,decide_eq_true large]
    exact ⟨i+1+1,Nat.add_le_add_right (Nat.add_le_add_right hi 1) 1,some (.inr true),run,rfl⟩
  · unfold flag arg branchArg
    rw [if_neg large,decide_eq_false large]
    exact ⟨0,le_rfl,none,⟨rfl,rfl⟩,rfl⟩

#print axioms run_branch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
