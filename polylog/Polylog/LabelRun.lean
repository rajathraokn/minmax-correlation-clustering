import Polylog.StackBudgetRun

/-! Write each label and both ledger counters in the original vertex order. A successful answer uses a leading one even on the empty vertex set. -/

namespace Polylog.Exact.LabelBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node bagBound)
open SizeBits (packLimit pairLimit pair_size pack_size)
open Fund.Replay (RequestJob Answer)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
variable {V : Type} [LinearOrder V] (G : Graph V)

def vector (f : V → ℕ) := listKey Nat.bits (G.verts.sort.map f)

def book (s : Ledger V) := pairBits (vector G s.entries,vector G s.payments)

def answer (a : Replay.Answer V) := pairBits (vector G a.1,book G a.2)

def labels : Option (V → ℕ) → Word
  | none => []
  | some f => true :: vector G f

theorem as_set (f : V → ℕ) : vector G f = setKey (fun v => (f v).bits) G.verts := by
  rw [vector,setKey,listKey,listKey,List.map_map]
  rfl

theorem vector_length (f : V → ℕ) {b : ℕ} (size : ∀ v ∈ G.verts, f v ≤ b) :
    (vector G f).length ≤ bagBound G.verts.card b := by
  rw [as_set]
  refine ScaleInput.set_size G.verts _ le_rfl (fun v hv => ?_)
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact (size v hv).trans_lt Nat.lt_two_pow_self

variable [Fintype V] [DecidableRel G.hard] (b k : ℕ) (L : EventLog V) (x : RootPoint V)

noncomputable def job (j : RequestJob V) :=
  pack (TaskBits.job G b k L x j.work) (setKey node j.domain) (book G j.book)
end

/-! A zero vector needs only a list of the right length. In particular a skipped job can project the entries column of the initial ledger, even when its traversal word is empty. -/

section
def zeroes (xs : Word) := walk (fun _ => []) [] xs

noncomputable def zeroes_machine : PolyComputes zeroes :=
  walk_machine (const_computes []) (const_computes []) id_computes

theorem zeroes_eq {V : Type} [LinearOrder V] (G : Graph V) (c : V → Word) :
    zeroes (setKey c G.verts) = vector G (fun _ => 0) := by
  have h := Compile.walk_eq (f := fun _ => []) (c := []) G.verts.sort c
    (fun _ => Nat.bits 0) (fun _ _ => Nat.zero_bits.symm)
  exact h.trans (as_set G (fun _ => 0)).symm

def emptyOutput (w : Word) := pairBits (zeroes (extractPrefix w),w)

noncomputable def empty_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => emptyOutput (f x)) :=
  (after (after m extractPrefix_computes) zeroes_machine).pair m

theorem empty_eq {V : Type} [LinearOrder V] (G : Graph V) (s : Ledger V) :
    emptyOutput (book G s) = answer G (Replay.zeroReply s) := by
  have one : extractPrefix (book G s) = vector G s.entries := extractPrefix_pairBits _ _
  rw [emptyOutput,one,as_set,zeroes_eq]
  rfl

def starting (xs : Word) := pairBits (zeroes xs,zeroes xs)

noncomputable def starting_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => starting (f x)) :=
  (after m zeroes_machine).pair (after m zeroes_machine)

theorem starting_eq {V : Type} [LinearOrder V] (G : Graph V) (c : V → Word) :
    starting (setKey c G.verts) = book G Ledger.start := by
  rw [starting,zeroes_eq]
  rfl
end

/-! The initial traversal is a singleton list even for a small request. Its first entry, the full vertex list and two zero columns determine the initial replay job. -/

section
def startJob (w stack : Word) :=
  let xs := vertices (items w)
  pack (WordList.head stack.tail) xs (starting xs)

noncomputable def start_machine {a c : Word → Word} (w : PolyComputes a) (s : PolyComputes c) :
    PolyComputes (fun x => startJob (a x) (c x)) :=
  let xs := after (after w items_computes) vertices_machine
  let j := after (after s WordOperations.tail_computes) WordList.head_computes
  pack_computes j xs (starting_machine xs)

variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

theorem start_eq :
    startJob (SeedBits.input G k L) (SweepBits.init G b k L x) =
      job G b k L x (Replay.beginJob (Machine.plan G b k) (Store.root G b k x)) := by
  let r := Store.root G b k x
  have head : WordList.head (SweepBits.init G b k L x).tail =
      TaskBits.job G b k L x ⟨r.k,[],r⟩ :=
    WordList.head_cons _ []
  dsimp only [startJob]
  rw [head,SeedBits.input,items_pack,vertices_eq,starting_eq]
  rfl

omit [Fintype V] [DecidableRel G.hard] in
theorem project (a : Replay.Answer V) :
    true :: extractPrefix (answer G a) = labels G (some a.1) := by
  rw [answer,extractPrefix_pairBits]
  rfl
end

end Polylog.Exact.LabelBits
