import Polylog.ObserveModel

/-! A pass over a list retains one common context. The correctness
proof only needs to cover elements actually present. Use the same
operator for flatMap with a single bounded concatenation at the end. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

def walk (f : Word → Word) (c w : Word) := WordList.mapWith f (pairBits (c,w))

noncomputable def walk_machine {f c w : Word → Word}
    (m : PolyComputes f) (a : PolyComputes c) (b : PolyComputes w) :
    PolyComputes (fun x => walk f (c x) (w x)) :=
  after (a.pair b) (WordList.mapWith_computes m)

theorem walk_eq {A : Type} {f : Word → Word} {c : Word}
    (l : List A) (src out : A → Word)
    (ok : ∀ i ∈ l, f (pairBits (c,src i)) = out i) :
    walk f c (WordList.encode (l.map src)) = WordList.encode (l.map out) := by
  rw [walk,WordList.mapWith_encode,List.map_map]
  exact congrArg WordList.encode (List.map_congr_left ok)

noncomputable def collect (f : Word → Word) (c w : Word) :=
  ShortFold.run Join.snoc (walk f c w)

noncomputable def collect_machine {f c w : Word → Word}
    (m : PolyComputes f) (a : PolyComputes c) (b : PolyComputes w) :
    PolyComputes (fun x => collect f (c x) (w x)) :=
  after (walk_machine m a b) (ShortFold.machine Join.snoc_machine)

theorem collect_eq {A B : Type} {f : Word → Word} {c : Word}
    (l : List A) (src : A → Word) (out : B → Word) (each : A → List B)
    (ok : ∀ i ∈ l, f (pairBits (c,src i)) = WordList.encode ((each i).map out)) :
    collect f c (WordList.encode (l.map src)) =
      WordList.encode ((l.flatMap each).map out) := by
  rw [collect,walk_eq l src (fun i => WordList.encode ((each i).map out)) ok,
    List.map_flatMap,List.flatMap_def]
  have h := Join.eq (l.map fun i => (each i).map out)
  simpa only [List.map_map,Function.comp_def] using h

noncomputable def first {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => extractPrefix (f x)) := after m extractPrefix_computes

noncomputable def second {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => discardPrefix (f x)) := after m discardPrefix_computes

noncomputable def prepend (b : Bool) {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => b :: f x) := after m (WordOperations.prefix_computes b)

end Polylog.Exact.Compile
