import Polylog.BareExtract

/-! Count the number of extraction calls containing each vertex. A batch charges the ledger at the actual entry state of each child. Repeated keys are charged separately. -/

namespace Polylog.Fund.Tally
open Finset Anchor Windows Shared
open Bare (Job collect)

section
variable {V I : Type}

abbrev Count (V : Type) := Ledger V → V → ℕ

def Funded (P : Plan V) (g : Job V) (c : Count V) (need : V → ℕ) :=
  ∀ s v, c s v + P.R * s.entries v ≤ need v + P.R * (g s).2.entries v

def batch (g : I → Job V) (c : I → Count V) : List I → Count V
  | [], _, _ => 0
  | i :: is, s, v => c i s v + batch g c is (g i s).2 v

theorem batch_bound [DecidableEq I] {P : Plan V} {g : I → Job V} {c : I → Count V}
    {need : I → V → ℕ} {l : List I} (ok : ∀ i ∈ l, Funded P (g i) (c i) (need i))
    (s : Ledger V) (v : V) :
    batch g c l s v + P.R * s.entries v ≤ requests need l v +
      P.R * (collect g l s).2.entries v := by
  induction l generalizing s with
  | nil => simp [batch,requests,collect]
  | cons i l ih =>
    have head := ok i List.mem_cons_self s v
    have tail := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (g i s).2
    simp only [batch,requests,Pi.add_apply,collect]
    omega
end

/-! Only one direction of Pivot.is_child is needed for runtime. Every free child entry consumes an actual ledger entry, independently of signal assumptions and window validity. -/

section
variable {V I : Type} (Q : Pivot V) (W : Windows V I) (Z : Finset V) (w : List (I × ℕ))

theorem child_entry (i : I × ℕ) (v : V) (mem : v ∈ Q.child W w Z i) :
    v ∈ Q.pool Z ∧ (Q.book W).member w v i = true := by
  obtain ⟨hit,free,inside⟩ := mem_filter.mp mem
  simp only [Pivot.free,Bool.and_eq_true_iff,decide_eq_true_eq] at free
  obtain ⟨dist,eq⟩ := free
  refine ⟨mem_filter.mpr ⟨hit,?_⟩,?_⟩
  · simp [Pivot.active,dist,eq]
  · rw [Pivot.book_member eq]
    exact inside

variable [DecidableEq V]

theorem scheduled_fee (R : ℕ) (v : V) :
    requests (fees Q W Z w R) w v ≤ R * enter Q W Z w v := by
  suffices ∀ l : List (I × ℕ), requests (fees Q W Z w R) l v ≤
      R * (if v ∈ Q.pool Z then (l.filter ((Q.book W).member w v)).length else 0) from this w
  intro l
  induction l with
  | nil => simp [requests]
  | cons i l ih =>
    rw [requests,Pi.add_apply]
    by_cases h : v ∈ Q.child W w Z i
    · obtain ⟨mem,hit⟩ := child_entry Q W Z w i v h
      simp only [mem,ite_true] at ih
      simp only [fees,reserve,h,ite_true,mem,List.filter_cons,hit,List.length_cons,Nat.mul_succ]
      omega
    · simp only [fees,reserve,h,ite_false,zero_add]
      refine ih.trans (Nat.mul_le_mul_left _ ?_)
      split
      · simp only [List.filter_cons]
        split <;> simp
      · exact le_rfl

theorem deposit_fee (P : Plan V) (s : Ledger V) (v : V) :
    requests (fees Q W Z w P.R) w v + P.R * s.entries v ≤
      P.R * (s.post (Q.pool Z) (Q.book W) w).entries v := by
  change _ ≤ P.R * (s.entries v + enter Q W Z w v)
  rw [Nat.mul_add,add_comm]
  exact Nat.add_le_add_left (scheduled_fee Q W Z w P.R v) _
end

/-! Fresh jobs pay for themselves out of the deposit made before any of the jobs execute. -/

section
variable {V I : Type} [DecidableEq V] (P : Plan V) (Q : Pivot V) (W : Windows V I)

def turn (Z : Finset V) (l : List I) (new : I × ℕ → Finset V → Job V)
    (price : I × ℕ → Finset V → Count V) (s : Ledger V) :=
  let w := Q.scheduled W Z l s P.L P.R
  batch (fun i => new i (Q.child W w Z i)) (fun i => price i (Q.child W w Z i))
    w (s.post (Q.pool Z) (Q.book W) w)

theorem turn_bound [DecidableEq I] (order : List V) (Z : Finset V) (l : List I)
    (new : I × ℕ → Finset V → Job V) (price : I × ℕ → Finset V → Count V)
    (ok : ∀ i X, Funded P (new i X) (price i X) (reserve X P.R)) (s : Ledger V) (v : V) :
    turn P Q W Z l new price s v + P.R * s.entries v ≤
      P.R * (Bare.turn P order Q W Z l new s).2.entries v := by
  let w := Q.scheduled W Z l s P.L P.R
  let start := s.post (Q.pool Z) (Q.book W) w
  let g := fun i => new i (Q.child W w Z i)
  let c := fun i => price i (Q.child W w Z i)
  have old := deposit_fee Q W Z w P s v
  have h := batch_bound (P := P) (g := g) (c := c) (need := fees Q W Z w P.R)
    (l := w) (fun i _ => ok i _) start v
  change batch g c w start v + P.R * s.entries v ≤ P.R * (collect g w start).2.entries v
  change requests _ w v + P.R * s.entries v ≤ P.R * start.entries v at old
  omega
end

/-! The selected anchor and its schedule can depend on all prior answers. The inequality is pointwise for the particular choices made. -/

section
variable {V : Type} [DecidableEq V] (P : Plan V) (D : Page V)

def pick (new : ℕ → V → V → ℕ → Finset V → Job V)
    (price : ℕ → V → V → ℕ → Finset V → Count V)
    (U : Finset V) (f : Slot → V → ℕ) (Z : Finset V) : Count V :=
  match D.T.select Z with
  | none => fun _ _ => 0
  | some (j,x,c) =>
    let F := D.T.F j
    let A := D.A j
    let J := A.family F x c (rep D.T.order ((Blueprint.blank D).domain U j) (f j))
    turn P (J.pivot F) ((A.bank F c).windows (A.values F c)) Z
      (List.finRange (opponents F c).length) (fun i => new j c ((opponents F c).get i.1) i.2)
      (fun i => price j c ((opponents F c).get i.1) i.2)

theorem pick_bound (new : ℕ → V → V → ℕ → Finset V → Job V)
    (price : ℕ → V → V → ℕ → Finset V → Count V)
    (ok : ∀ j c (i : Table.Index (D.T.F j) c × ℕ) X,
      let v := (opponents (D.T.F j) c).get i.1
      Funded P (new j c v i.2 X) (price j c v i.2 X) (reserve X P.R))
    (U : Finset V) (f : Slot → V → ℕ) (Z : Finset V) (s : Ledger V) (v : V) :
    pick P D new price U f Z s v + P.R * s.entries v ≤
      P.R * (Bare.pick P D new U f Z s).2.entries v := by
  unfold pick Bare.pick
  cases h : D.T.select Z with
  | none => exact (Nat.zero_add _).le
  | some z =>
    rcases z with ⟨j,x,c⟩
    exact turn_bound P _ _ _ _ _ _ _ (ok j c) s v
end

/-! Only child calls contribute here. Charge one unit for the surrounding node separately, once before the complete loop. -/

section
variable {V : Type}

def rounds (step : Rounds.Step V (Ledger V)) (cost : Finset V → Count V) :
    ℕ → Finset V → Count V
  | 0, _, _, _ => 0
  | n+1, Z, s, v =>
    if Z.card = 0 then 0 else
    let out := step Z s
    cost Z s v + rounds step cost n (Rounds.rest Z out.1) out.2 v

theorem rounds_bound (P : Plan V) (step : Rounds.Step V (Ledger V))
    (cost : Finset V → Count V) (ok : ∀ Z s v,
      cost Z s v + P.R * s.entries v ≤ P.R * (step Z s).2.entries v)
    (n : ℕ) (Z : Finset V) (s : Ledger V) (v : V) :
    rounds step cost n Z s v + P.R * s.entries v ≤
      P.R * (Rounds.run step n Z s).2.entries v := by
  induction n generalizing Z s with
  | zero => simp [rounds,Rounds.run]
  | succ n ih =>
    rw [rounds,Rounds.run]
    by_cases empty : Z.card = 0
    · simp [empty]
    · have h := ok Z s v
      have t := ih (Rounds.rest Z (step Z s).1) (step Z s).2
      simp only [empty,ite_false]
      omega
end

end Polylog.Fund.Tally
