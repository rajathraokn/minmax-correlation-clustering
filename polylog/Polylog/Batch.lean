import Polylog.Call

namespace Polylog.Fund
open Finset Shared
variable {V I : Type}

def requests (need : I → V → ℕ) : List I → V → ℕ
  | [] => 0
  | i :: l => need i + requests need l

/-- Answers can be accessed by index without a proof of list membership.
Repeated requests are allowed and each is charged. -/
def batch [DecidableEq I] (task : I → Task V) :
    List I → State V → (I → V → ℕ) × State V
  | [], s => (fun _ _ => 0,s)
  | i :: l, s =>
      let a := task i s
      let z := batch task l a.2
      (fun j => if j = i then a.1 else z.1 j,z.2)

variable {P : Plan V} {s : State V} {a b : V → ℕ}
    {U : I → Finset V} {d : I → Matrix V} {τ : I → ℚ} {w : List I}
    {need : I → V → ℕ} {task : I → Task V}

theorem batch_spec [DecidableEq I]
    (jobs : ∀ i ∈ w, Contract P (task i) (need i) (U i) (d i) (τ i))
    (ok : Good P s (a + requests need w) (b + requests need w)) :
    let z := batch task w s
    Good P z.2 a b ∧ s.score ≤ z.2.score ∧
      ∀ i ∈ w, Partition P z.2 (U i) (d i) (τ i) (z.1 i) := by
  induction w generalizing s with
  | nil => exact ⟨by simpa [requests,batch] using ok,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨start,inc,part⟩ := jobs i (List.mem_cons_self ..) s (a + requests need l)
      (b + requests need l) (by simpa only [requests,add_assoc,add_comm,add_left_comm] using ok)
    obtain ⟨last,inc',parts⟩ := ih (fun j hj => jobs j (List.mem_cons_of_mem _ hj)) start
    rw [batch]
    refine ⟨last,inc.trans inc',fun j hj => ?_⟩
    dsimp only
    split
    next eq => subst j; exact part.grow inc'
    next ne => exact parts j ((List.mem_cons.mp hj).resolve_left ne)

end Polylog.Fund

