import Polylog.RecoverRun

/-! The history is the last component of each frame. Append an answer directly to the saved frame, in chronological order. One leading bit distinguishes an active stack from a completed answer. -/

namespace Polylog.Exact.ReplyBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)

section
def deliverWord (ans rest : Word) :=
  if rest.head?.getD false then
    true :: WordList.cons (WordList.head rest ++ WordList.cons ans []) (WordList.tail rest)
  else false :: ans

noncomputable def deliver_machine {a r : Word → Word} (ans : PolyComputes a) (rest : PolyComputes r) :
    PolyComputes (fun w => deliverWord (a w) (r w)) :=
  let extra := WordList.cons_computes ans (const_computes [])
  let parent := (after rest WordList.head_computes).append extra
  let next := WordList.cons_computes parent (after rest WordList.tail_computes)
  (after rest head_computes).cond (Compile.prepend true next) (Compile.prepend false ans)

def routeWord (res stackWord : Word) :=
  if res.head?.getD false then
    true :: WordList.cons (pairBits (res.tail,[])) stackWord
  else deliverWord res.tail (WordList.tail stackWord)

noncomputable def route_machine {f s : Word → Word} (res : PolyComputes f)
    (stackWord : PolyComputes s) :
    PolyComputes (fun w => routeWord (f w) (s w)) :=
  let payload := after res WordOperations.tail_computes
  let child := payload.pair (const_computes [])
  let next := WordList.cons_computes child stackWord
  (after res head_computes).cond (Compile.prepend true next)
    (deliver_machine payload (after stackWord WordList.tail_computes))

def advance (f : Word → Word) (w : Word) :=
  if w.head?.getD false then routeWord (f (WordList.head w.tail)) w.tail else w

noncomputable def advance_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (advance f) :=
  let s := WordOperations.tail_computes
  let res := after (after s WordList.head_computes) m
  head_computes.cond (route_machine res s) id_computes

theorem advance_cons (f : Word → Word) (w r : Word) :
    advance f (true :: WordList.cons w r) = routeWord (f w) (WordList.cons w r) := by
  change routeWord (f (WordList.head (WordList.cons w r))) _ = _
  rw [WordList.head_cons,List.tail_cons]
end

/-! The local machine may forget the unconsumed suffix when it finishes. Its domain of correctness is restricted to the top frame of a certified execution. -/

section
variable {J A : Type} (job : J → Word) (ans : A → Word)

def frame (p : Dialogue.Frame J A) := pairBits (job p.1,listKey ans p.2)

def state : Dialogue.State J A → Word
  | .inl a => false :: ans a
  | .inr l => true :: listKey (frame job ans) l

def response : Except J (A × List A) → Word
  | .error j => true :: job j
  | .ok (a,_) => false :: ans a

theorem frame_snoc (j : J) (h : List A) (a : A) :
    frame job ans (j,h) ++ WordList.cons (ans a) [] = frame job ans (j,h ++ [a]) := by
  simp only [frame,listKey,List.map_append,WordList.encode_append,List.map_cons,List.map_nil,
    WordList.encode,pairBits,List.append_assoc]

theorem deliver_eq (a : A) (l : List (Dialogue.Frame J A)) :
    deliverWord (ans a) (listKey (frame job ans) l) =
      state job ans (Dialogue.deliver a l) := by
  rcases l with _ | ⟨⟨j,h⟩,qs⟩
  · rfl
  change true :: WordList.cons
    (WordList.head (WordList.cons (frame job ans (j,h)) (listKey (frame job ans) qs)) ++
      WordList.cons (ans a) [])
    (WordList.tail (WordList.cons (frame job ans (j,h)) (listKey (frame job ans) qs))) =
    true :: WordList.cons (frame job ans (j,h ++ [a])) (listKey (frame job ans) qs)
  rw [WordList.head_cons,WordList.tail_cons,frame_snoc]

def Implements (F : J → Read J A A) (legal : J → A → Prop) (f : Word → Word) :=
  ∀ j a, legal j a → ∀ h, History F legal j h →
    f (frame job ans (j,h)) = response job ans (F j h)

variable {job ans} {F : J → Read J A A} {legal : J → A → Prop} {f : Word → Word}
    {s : Dialogue.State J A} {z : A} {n : ℕ}

theorem advance_eq (ok : Implements job ans F legal f) (p : Ready F legal s z n) :
    advance f (state job ans s) = state job ans (Dialogue.tick F s) := by
  cases p with
  | last => rfl
  | @frame j h a l _ _ _ good hist _ _ =>
    change advance f (true :: WordList.cons (frame job ans (j,h)) (listKey (frame job ans) l)) = _
    rw [advance_cons,ok j a good h hist,Dialogue.tick]
    cases F j h with
    | error => rfl
    | ok x =>
      rcases x with ⟨b,t⟩
      change deliverWord (ans b)
        (WordList.tail (WordList.cons (frame job ans (j,h)) (listKey (frame job ans) l))) = _
      rw [WordList.tail_cons]
      exact deliver_eq job ans b l
end

/-! The same local machine handles every job on an execution. The simulation requires neither decoding the abstract state nor injectivity of the encoders. -/

section
variable {J A : Type} {job : J → Word} {ans : A → Word}
    {F : J → Read J A A} {legal : J → A → Prop} {f : Word → Word}
    {s : Dialogue.State J A} {z : A} {n : ℕ}

theorem advance_many (ok : Implements job ans F legal f) (p : Ready F legal s z n)
    (i : ℕ) :
    (advance f)^[i] (state job ans s) = state job ans ((Dialogue.tick F)^[i] s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact advance_eq ok (p.iterate i)

theorem final_eq (ok : Implements job ans F legal f) {j : J} (good : legal j z)
    (p : Covers F legal (F j) z n) {i : ℕ} (limit : 2*n+1 ≤ i) :
    (advance f)^[i] (state job ans (Dialogue.start j)) = false :: ans z := by
  have done := Dialogue.clock good p limit
  obtain ⟨_,_,cert⟩ := p
  rw [advance_many ok (Dialogue.initial good cert),done]
  rfl
end

end Polylog.Exact.ReplyBits
