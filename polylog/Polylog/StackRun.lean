import Polylog.FirstRun

/-! A terminal error has a false leading bit. On success the next bit is the list constructor, so the stack can contain an empty job without being empty itself. -/

namespace Polylog.Exact.StackBits
open Compile Work Fund Shared
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open Fund.Front (State Job expand pending failure step valid start)

section
def resume (out rest : Word) :=
  if out.head?.getD false then true :: (out.tail ++ rest) else out

noncomputable def resume_machine {a b : Word → Word} (out : PolyComputes a) (rest : PolyComputes b) :
    PolyComputes (fun x => resume (a x) (b x)) :=
  (after out head_computes).cond
    (Compile.prepend true ((after out WordOperations.tail_computes).append rest)) out

def pop (handle : Word → Word) (w : Word) :=
  if w.head?.getD false then
    if w.tail.head?.getD false then
      resume (handle (WordList.head w.tail)) (WordList.tail w.tail)
    else w
  else w

noncomputable def pop_machine {h : Word → Word} (handle : PolyComputes h) :
    PolyComputes (pop h) :=
  let stack := WordOperations.tail_computes
  let out := after (after stack WordList.head_computes) handle
  let next := resume_machine out (after stack WordList.tail_computes)
  head_computes.cond ((after stack head_computes).cond next id_computes) id_computes

theorem pop_cons (h : Word → Word) (j rest : Word) :
    pop h (true :: WordList.cons j rest) = resume (h j) rest := by
  change resume (h (WordList.head (WordList.cons j rest))) (WordList.tail (WordList.cons j rest)) = _
  rw [WordList.head_cons,WordList.tail_cons]

theorem pop_empty (h : Word → Word) (done : h [] = [true]) (rest : Word) :
    pop h (true :: WordList.cons [] rest) = true :: rest := by
  rw [pop_cons,done]
  rfl
end

/-! It suffices to implement the handler on reachable heads. The implementation never has to decode a job that cannot arise from the root. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)
    (job : Job V → Word) (fault : Fault V E → Word) (handle : Word → Word)

def encode : State V E → Word
  | .error e => false :: fault e
  | .ok l => true :: listKey job l

theorem pop_eq (s : State V E)
    (ok : ∀ j ∈ pending s, handle (job j) = encode job fault (expand P read j)) :
    pop handle (encode job fault s) = encode job fault (step P read s) := by
  rcases s with e | (_ | ⟨j,qs⟩)
  · rfl
  · rfl
  have eq := ok j (List.mem_cons_self ..)
  change pop handle (true :: WordList.cons (job j) (listKey job qs)) = _
  rw [pop_cons,eq,step]
  cases expand P read j with
  | error e => rfl
  | ok ys =>
    change true :: (listKey job ys ++ listKey job qs) = true :: listKey job (ys ++ qs)
    rw [listKey,listKey,listKey,List.map_append,WordList.encode_append]

variable (root : Request V)

def Simulates : Prop :=
  ∀ j : Job V, Reader.Reach P read root j.path j.need → j.path.length + j.n = root.k →
    handle (job j) = encode job fault (expand P read j)

theorem iterate_eq (ok : Simulates P read job fault handle root) (n : ℕ) :
    (pop handle)^[n] (encode job fault (start root)) =
      encode job fault ((step P read)^[n] (start root)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    apply pop_eq
    intro j mem
    have q := (Front.sweep_prefix P read root n).1 j mem
    exact ok j q.1 q.2
end

/-! Any upper bound on the number of calls suffices. Overrunning the traversal preserves its result, including a failure with an empty payload. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)
    (job : Job V → Word) (fault : Fault V E → Word) (handle : Word → Word)

def result : Option (Fault V E) → Word
  | none => [true]
  | some e => false :: fault e

omit [DecidableEq V] in
theorem finished (s : State V E) (empty : pending s = []) :
    encode job fault s = result fault (failure s) := by
  cases s with
  | error => rfl
  | ok l =>
    change l = [] at empty
    rw [empty]
    rfl

theorem run_eq (root : Request V) (ok : Simulates P read job fault handle root)
    {n : ℕ} (limit : Reader.calls P read root.k [] root ≤ n) :
    (pop handle)^[n] (encode job fault (start root)) =
      result fault (failure (Reader.walk P read root.k [] root)) := by
  obtain ⟨empty,e⟩ := Front.sweep P read root limit
  rw [iterate_eq P read job fault handle root ok,finished job fault _ empty,e]
end

end Polylog.Exact.StackBits
