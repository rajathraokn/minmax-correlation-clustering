import Polylog.GraphStarter

/-! Lookup by an injective key. Duplicates are harmless whenever each
occurrence of a key carries the same value. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

def matchesKey (x : Word) :=
  Agree.test (pairBits (extractPrefix x,extractPrefix (discardPrefix x)))

noncomputable def matchesKey_machine : PolyComputes (fun x => [matchesKey x]) :=
  after (extractPrefix_computes.pair (first discardPrefix_computes)) Agree.machine

noncomputable def fetch (k w : Word) :=
  (WordList.Find.run matchesKey (pairBits (k,w))).tail

noncomputable def fetch_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => fetch (f x) (g x)) :=
  after (after (a.pair b) (WordList.Find.run_computes matchesKey_machine))
    WordOperations.tail_computes

theorem fetch_eq {A : Type} (src key : A → Word) (inj : Function.Injective key)
    (h : ∀ i, extractPrefix (src i) = key i) {l : List A} {j : A} (mem : j ∈ l) :
    fetch (key j) (listKey src l) = src j := by
  rw [fetch,listKey,WordList.Find.run_encode]
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    rw [List.map_cons,List.find?_cons,matchesKey,extractPrefix_pairBits,
      discardPrefix_pairBits,h,Agree.pair]
    by_cases e : j = i
    · subst i; simp [WordList.Find.optionEncode]
    · have ne := mt (@inj j i) e
      simp only [ne,decide_false]
      exact ih ((List.mem_cons.mp mem).resolve_left e)

noncomputable def positive (w u v : Word) :=
  let r := fetch u w
  let e := fetch v (extractPrefix (discardPrefix r))
  extractPrefix (discardPrefix e)

noncomputable def positive_machine {f g h : Word → Word}
    (a : PolyComputes f) (b : PolyComputes g) (d : PolyComputes h) :
    PolyComputes (fun x => positive (f x) (g x) (h x)) :=
  first (second (fetch_machine d (first (second (fetch_machine b a)))))

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard]

theorem positive_eq (hc : Function.Injective c) (full : G.verts = Finset.univ) (u v : V) :
    positive (graph c G) (c u) (c v) = BinaryRational.encode (G.pos u v) := by
  have mem (i : V) : i ∈ G.verts.sort := by simp [full]
  have r := fetch_eq (site c G) c hc (fun _ => extractPrefix_pairBits ..) (mem u)
  have e := fetch_eq (weight c G u) c hc (fun _ => extractPrefix_pairBits ..) (mem v)
  simp only [positive,graph,r,site,discardPrefix_pairBits,extractPrefix_pairBits,links,e,weight]

end Polylog.Exact.Compile
