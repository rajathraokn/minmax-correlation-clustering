import Polylog.SavedPath
import Polylog.TicketCount

/-! A list of batch sizes for a single visit. The first batch builds
the root tape. Each descent selects just one raw history. The page
list bounds the entire level scan, also when a failure stops it early. -/
namespace Polylog.Fund
open Work Shared Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {L : EventLog V} {r : Request V} {u : Visit A P r}

namespace Visit

def slots (u : Visit A P r) (j : ℕ) := (u.data.raw A r j).N+1

def pageSlots (u : Visit A P r) :=
  ((u.data.schedule A r).levels r).map u.slots

omit [Fintype V] in
theorem Supported.slots_le (h : u.Supported L) (j : ℕ) : u.slots j ≤ L.length+1 := by
  have n : (u.data.raw A r j).N ≤ u.data.tape.N := Nat.sub_le ..
  exact Nat.succ_le_succ (n.trans h.loaded.1)

omit [Fintype V] in
theorem Supported.page_cost (h : u.Supported L) :
    u.pageSlots.sum ≤ A.H*(L.length+1) := by
  let levels := (u.data.schedule A r).levels r
  have len : levels.length ≤ A.H := by
    apply (List.length_filter_le _ _).trans
    rw [List.length_range]
    have a := u.ready.align
    exact lt_of_le_of_lt (a.rem.symm.trans_le a.params.depth) a.params.params.levels
  have all (l : List ℕ) : (l.map u.slots).sum ≤ l.length*(L.length+1) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (h.slots_le j)
  exact (all levels).trans (Nat.mul_le_mul_right _ len)

end Visit

namespace Track
variable (G : Graph V) [DecidableRel G.hard] (b k : ℕ) (L : EventLog V) (x : RootPoint V)

def walkLog : (a : Address V) → existsAt G b k L x a → Stored G b k L x a × List ℕ
  | [], p => (first (init p),[L.length+1])
  | t::a, p =>
    let z := walkLog a (tail p)
    let u := (z.1.snap.restore L z.1.ready).2
    (z.1.advance t p,u.slots (Page.level t) :: z.2)

theorem walkLog_spec (a : Address V) (p : existsAt G b k L x a) :
    let z := walkLog G b k L x a p
    z.1 = walkStored G b k L x a p ∧ z.2.length = a.length+1 ∧
      z.2.sum ≤ (a.length+1)*(L.length+1) := by
  induction a with
  | nil => simp [walkLog,walkStored]
  | cons t a ih =>
    let z := walkLog G b k L x a (tail p)
    have h := z.1.track.supported.slots_le (Page.level t)
    obtain ⟨eq,len,cost⟩ := ih (tail p)
    rw [walkLog,walkStored]
    dsimp only
    refine ⟨congrArg (fun w : Stored G b k L x a => w.advance t p) eq,?_,?_⟩
    · rw [List.length_cons,List.length_cons,len]
    · rw [List.length_cons,List.sum_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add cost h

def perVisit (A : Scale) (length depth : ℕ) := (depth+1+A.H)*(length+1)

theorem visit_slots (a : Address V) (p : existsAt G b k L x a) :
    let z := walkLog G b k L x a p
    let u := (z.1.snap.restore L z.1.ready).2
    z.2.sum + u.pageSlots.sum ≤ perVisit (chooseScale G.verts.card b) L.length a.length := by
  let z := walkLog G b k L x a p
  dsimp only [perVisit]
  rw [Nat.add_mul]
  exact Nat.add_le_add (walkLog_spec G b k L x a p).2.2 z.1.track.supported.page_cost

end Track
end Polylog.Fund
