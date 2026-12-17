import CorrelationClustering.AstraDevicePatchLoader
import CorrelationClustering.AstraDeviceBranchFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 4096 in
def scaledBranch {P : Type} [Fintype P] (p : Table P) (u : P) :=
  optionalCall (seqTable (rescaleJob p u) clearChild (fun _ => false))

def scaledArg (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let l := (enumerate xs Q).toFinset.card
  let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
  let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
  if 1 < Q.card then
    let d := heavyInput src H B r l scale
    (jobTape (d.1,scaleTape Z,d.2.2),57*heavyLimit src r scale+9)
  else ([],0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3200000 in
theorem run_scaled_branch (hn : 0 < n) (read : Query (Fin n)) (Q H : Finset (Fin n))
    (B r Z : ℕ) (a t z : Tape) {P : Type} [Fintype P]
    {p : Table P} {u v : P} {l : ℕ}
    (patch : Stops p (u,unary n,scaleTape Z,[],[])
      (v,unary n,scaleTape (heavyZ (rounds n) Z),[],[]) l)
    (cost : l ≤ 100*(n+heavyZ (rounds n) Z+1)) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let arg := scaledArg read Q H B r Z
    let g := (retainBranch xs get H Q (parentNext read B r Z)).1
    let flag := decide (1 < Q.card)
    ∃ i ≤ arg.2, ∃ c, Stops (scaledBranch p u) (if flag then some (.inl (.inl (.inl .beginLoad))) else none,a,t,z,false::arg.1)
        (c,a,t,z,protect (returned flag (sourceValue g.val) xs []) []) i ∧ Option.isSome c = flag := by
  intro xs get arg g flag
  by_cases large : 1 < Q.card
  · let l := (enumerate xs Q).toFinset.card
    let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
    let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
    let out := (retainExecute (List.nodup_finRange n) B (startWord n r).1.1 1 H l scale src).1
    let v := protect (writtenIds (xs.map (sourceValue out.val)) []) []
    obtain ⟨i,hi,h⟩ := patched_heavy hn src H B r l Z a t z patch cost
    have last : Stops clearChild (false,false::a,false::t,false::z,v) (true,a,t,z,v) 1 :=
      ⟨rfl,rfl⟩
    have run := optional_stops (seq_stops (q := clearChild) (fun _ => false) h last)
    unfold flag arg g scaledArg retainBranch
    rw [if_pos large,if_pos large,decide_eq_true large]
    exact ⟨i+1+1,Nat.add_le_add_right (Nat.add_le_add_right hi 1) 1,some (.inr true),run,rfl⟩
  · unfold flag arg scaledArg
    rw [if_neg large,decide_eq_false large]
    exact ⟨0,le_rfl,none,⟨rfl,rfl⟩,rfl⟩

theorem scaled_charge (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :
    (scaledArg read Q H B r Z).2 ≤ 2*(branchArg read Q H B r Z).2 := by
  unfold scaledArg branchArg
  dsimp only
  split <;> dsimp only <;> omega

variable {R : Type} [Fintype R]

set_option synthInstance.maxSize 8192 in
def finishScale (controller : Table R) (u : R) := seqTable (scaledBranch controller u) (guardTable packReturn)
  (fun c => .start (.inl (c.isSome,.inl (.inl (.inl (.inl (.inl .start)))))))

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3200000 in
theorem finish_scale (hn : 0 < n) (read : Query (Fin n)) (B r Z K : ℕ)
    (Q H S U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (p : Fitted n (Option (Fin n))) (lab : Fitted n (Fin n)) (z : Tape) (cap : passBudget n ≤ K)
    {controller : Table R} {entry final : R} {l : ℕ}
    (patch : Stops controller (entry,unary n,scaleTape Z,[],[])
      (final,unary n,scaleTape (heavyZ (rounds n) Z),[],[]) l)
    (cost : l ≤ 100*(n+heavyZ (rounds n) Z+1)) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let w := layerSuffix S U (sourceValue p.val) z
    let state := savedTapes read Z w
    let flag := decide (1 < Q.card)
    let out := (retainFinal (List.nodup_finRange n) get S U u p lab).1
    let g := (retainBranch xs get H Q (parentNext read B r Z)).1
    let arg := scaledArg read Q H B r Z
    let start := sealTapes (decisionOut Q H U f b state []) arg.1
    let F := returnCost (4*K+6*state.length)+235*nodeCost read Z u K w
    ReturnSplitBound Q H U f b (sourceValue g.val) (xs.map (sourceValue lab.val)) K →
    ∃ i ≤ arg.2+1+(5*F+2),
      Stops (finishScale controller entry) (.inl (if flag then some (.inl (.inl (.inl .beginLoad))) else none),start)
        (.inr (.done (.inr (.inr (.inr .done)))),sealTapes
          ([],z,[],writtenIds (xs.map (sourceValue out.val)) []) []) i := by
  intro k xs get u w state flag out g arg start F post
  let d := decisionOut Q H U f b state []
  obtain ⟨i,hi,c,h,e⟩ := run_scaled_branch hn read Q H B r Z (protect d.1 []) (protect d.2.1 [])
    (protect d.2.2.1 []) patch cost
  obtain ⟨j,hj,t⟩ := pack_return hn read Z k K Q H S U f b (sourceValue g.val) p lab z cap post
  have lift := boxed_stops ([],[],[],[]) t
  change c.isSome = flag at e
  have he : Stops (guardTable packReturn)
      (.start (.inl (c.isSome,.inl (.inl (.inl (.inl (.inl .start)))))),
        sealTapes (decisionOut Q H U f b state (returned flag (sourceValue g.val) xs [])) [])
      (.done (.inr (.inr (.inr .done))),sealTapes
        ([],z,[],writtenIds (xs.map (sourceValue out.val)) []) []) (5*j+2) := by
    rw [e]
    exact lift
  refine ⟨i+1+(5*j+2),Nat.add_le_add (Nat.add_le_add_right hi 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hj) 2),?_⟩
  exact seq_stops (q := guardTable packReturn)
    (fun s => .start (.inl (s.isSome,.inl (.inl (.inl (.inl (.inl .start))))))) h he

#print axioms run_scaled_branch
#print axioms scaled_charge
#print axioms finish_scale
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
