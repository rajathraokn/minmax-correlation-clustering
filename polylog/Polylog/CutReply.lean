import Polylog.FinishRun

/-! Only an actual outstanding request constrains the following reply. This weaker condition permits unused replies in the first component of a sequential computation. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)

section
variable {J A X Y : Type} {legal : J → A → Prop} {r : Read J A X} {k : X → Read J A Y}
    {h : List A} {x : X}

def Valid (legal : J → A → Prop) (r : Read J A X) (h : List A) :=
  ∀ u a v j, h = u ++ a :: v → r u = .error j → legal j a

theorem from_history {F : J → Read J A A} {j : J} (hist : History F legal j h) :
    Valid legal (F j) h := by
  induction hist with
  | nil => intro u a v i eq; simp at eq
  | @snoc h k b _ req good ih =>
    intro u a v i eq failed
    rcases List.eq_nil_or_concat v with rfl | ⟨l,c,rfl⟩
    · have e : h ++ [b] = u ++ [a] := eq
      rw [List.append_inj_left' e rfl] at req
      rw [req] at failed
      cases failed
      have same : b = a := by simpa using List.append_inj_right' e rfl
      exact same ▸ good
    · have e : h ++ [b] = (u ++ a :: l) ++ [c] := by simpa using eq
      exact ih u a l i (List.append_inj_left' e rfl) failed

theorem Valid.first (ok : Valid legal (chain r k) h) : Valid legal r h := by
  intro u a v i cut fail
  exact ok u a v i cut (by rw [chain,fail])

theorem Valid.rest {u v : List A} (ok : Valid legal (chain r k) (u ++ v))
    (done : ∀ t, r (u ++ t) = .ok (x,t)) : Valid legal (k x) v := by
  intro l a t i cut fail
  exact ok (u ++ l) a t i (by rw [cut,List.append_assoc]) (by rw [chain,done]; exact fail)
end

/-! One bit distinguishes a child request from a value paired with the unused input. Sequential composition never needs to examine a child request. -/

section
def valueWord (x tape : Word) := false :: pairBits (x,tape)

noncomputable def value_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => valueWord (f w) (g w)) :=
  Compile.prepend false (a.pair b)

def continueWith (next : Word → Word) (w : Word) :=
  if w.head?.getD false then w else next w.tail

noncomputable def continue_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => continueWith g (f w)) :=
  (after a head_computes).cond a (after (after a WordOperations.tail_computes) b)

def respond (w : Word) :=
  if w.head?.getD false then w else false :: extractPrefix w.tail

noncomputable def respond_machine : PolyComputes respond :=
  head_computes.cond id_computes
    (Compile.prepend false (after WordOperations.tail_computes extractPrefix_computes))

def request (j tape : Word) :=
  if decide (tape = []) then true :: j else valueWord (WordList.head tape) (WordList.tail tape)

noncomputable def request_machine {f g : Word → Word} (job : PolyComputes f)
    (tape : PolyComputes g) : PolyComputes (fun w => request (f w) (g w)) :=
  (after tape isEmpty_computes).cond (Compile.prepend true job)
    (value_machine (after tape WordList.head_computes) (after tape WordList.tail_computes))

theorem request_cons (j a l : Word) :
    request j (WordList.cons a l) = valueWord a l := by
  have ne : WordList.cons a l ≠ [] := List.cons_ne_nil _ _
  simp only [request,ne,decide_false,Bool.false_eq_true,ite_false,WordList.head_cons,WordList.tail_cons]
end

/-! Use a prefix certificate for the abstract reader and a single equality for the word machine. No hypothesis about the machine on invalid tapes is required. -/

section
variable {J A X Y : Type} (job : J → Word) (ans : A → Word) (legal : J → A → Prop)

def Runs (r : Read J A X) (x : X) (out : Word) (f : Word → Word) :=
  ∀ h, Valid legal r h →
    (∃ j, r h = .error j ∧ f (listKey ans h) = true :: job j) ∨
    ∃ u v, h = u ++ v ∧ (∀ t, r (u ++ t) = .ok (x,t)) ∧
      f (listKey ans h) = valueWord out (listKey ans v)

theorem pure_run (x : X) (out : Word) :
    Runs job ans legal (ret x) x out (valueWord out) :=
  fun h _ => .inr ⟨[],h,rfl,fun _ => rfl,rfl⟩

variable {job ans legal} {r : Read J A X} {x : X} {y : Y} {k : X → Read J A Y}
    {out dest : Word} {f g : Word → Word}

theorem Runs.bind (p : Runs job ans legal r x out f)
    (q : Runs job ans legal (k x) y dest (fun t => g (pairBits (out,t)))) :
    Runs job ans legal (chain r k) y dest (fun t => continueWith g (f t)) := by
  intro h valid
  rcases p h valid.first with ⟨j,fail,eq⟩ | ⟨u,v,rfl,done,eq⟩
  · exact .inl ⟨j,by rw [chain,fail],by dsimp only; rw [eq]; rfl⟩
  rcases q v (valid.rest done) with ⟨j,fail,res⟩ | ⟨l,t,rfl,hit,res⟩
  · exact .inl ⟨j,by rw [chain,done]; exact fail,by dsimp only; rw [eq]; exact res⟩
  · refine .inr ⟨u ++ l,t,(List.append_assoc ..).symm,?_,?_⟩
    · intro s
      rw [List.append_assoc,chain,done]
      exact hit s
    · dsimp only
      rw [eq]
      exact res

theorem Runs.congr (p : Runs job ans legal r x out f)
    (same : ∀ t, f t = g t) : Runs job ans legal r x out g := by
  rw [← funext same]
  exact p
end

/-! At an actual request use single-valuedness to identify the reply. At the top frame discard the unused tape, which is hidden by the machine interface. -/

section
variable {J A X Y : Type} {job : J → Word} {ans : A → Word} {legal : J → A → Prop}

theorem ask_run (job : J → Word) (ans : A → Word) {j : J} {a : A}
    (unique : ∀ b, legal j b → b = a) :
    Runs job ans legal (ask j) a (ans a) (request (job j)) := by
  intro h valid
  cases h with
  | nil => exact .inl ⟨j,rfl,rfl⟩
  | cons b l =>
    have e := unique b (valid [] b l j rfl rfl)
    subst b
    exact .inr ⟨[a],l,rfl,fun _ => rfl,request_cons _ _ _⟩

def replaceValue (next : Word → Word) (w : Word) :=
  continueWith (fun z => valueWord (next (extractPrefix z)) (discardPrefix z)) w

noncomputable def replace_machine {f g : Word → Word} (a : PolyComputes f)
    (b : PolyComputes g) : PolyComputes (fun w => replaceValue g (f w)) :=
  continue_machine a (value_machine (after extractPrefix_computes b) discardPrefix_computes)

theorem Runs.map {r : Read J A X} {x : X} {out : Word} {f : Word → Word}
    (p : Runs job ans legal r x out f) (k : X → Y) (g : Word → Word) :
    Runs job ans legal (Dialogue.convert k r) (k x) (g out) (fun t => replaceValue g (f t)) := by
  apply p.bind (k := fun y => ret (k y))
    (g := fun w => valueWord (g (extractPrefix w)) (discardPrefix w))
  exact (pure_run job ans legal (k x) (g out)).congr (by
    intro t
    rw [extractPrefix_pairBits,discardPrefix_pairBits])

theorem Runs.reply {r : Read J A A} {a : A} {f : Word → Word}
    (p : Runs job ans legal r a (ans a) f) {h : List A} (valid : Valid legal r h) :
    respond (f (listKey ans h)) = ReplyBits.response job ans (r h) := by
  rcases p h valid with ⟨j,fail,eq⟩ | ⟨u,v,rfl,done,eq⟩
  · rw [eq,fail]
    rfl
  · rw [eq,done]
    change false :: extractPrefix (pairBits (ans a,listKey ans v)) = false :: ans a
    rw [extractPrefix_pairBits]
end

end Polylog.Exact.ReadBits
