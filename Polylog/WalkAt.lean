import Polylog.SavedPath

namespace Polylog
variable {I X E : Type} [DecidableEq I]

theorem scan_congr (fallback : X) (l : List I) (f g : I → Except E X)
    (eq : ∀ i ∈ l, f i = g i) : scan fallback f l = scan fallback g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [scan,eq i (List.mem_cons_self ..),
      ih (fun j m => eq j (List.mem_cons_of_mem _ m))]

end Polylog

/-! The journal and the shelf appear only in a proof of admissibility.
The running program can store the event log alone. -/
namespace Polylog.Fund.Compute
open Work Shared Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

structure Good : Prop where
  size : 0 < G.verts.card
  positive : 0 < b
  memory : ∃ J S, (referenceStore G b k).inv (J,S,L)

variable (x : RootPoint V)

def query := (mainModel G (k / den G) (L.latest none)).run (chooseScale G.verts.card b).meshSize

abbrev Reach (a : Address V) (r : Request V) :=
  Reader.Reach (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
    (Store.root G b k x) a r

variable (valid : Good G b k L) (q : query G b k L = some x)

include valid q in
theorem trackAt (a : Address V) (r : Request V) (path : Reach G b k L x a r) (large : ¬r.small) :
    ∃ u, Track G b k L x a r u := by
  obtain ⟨J,S,h⟩ := valid.memory
  obtain ⟨u,hit,_⟩ := lookup_complete G b k valid.size valid.positive S L h.2.2 x a r ⟨q,path,large⟩
  exact ⟨u,Lookup.picked hit⟩

attribute [local irreducible] Model.run Schedule.Source.prepare

def visitAt (valid : Good G b k L) (q : query G b k L = some x)
    (a : Address V) (r : Request V) (path : Reach G b k L x a r) (large : ¬r.small) :
    {u // Lookup.pick G b k L x a r = some u} :=
  let p := trackAt G b k L x valid q a r path large
  ⟨(Track.getStored G b k L x a r p).val,Track.stored_agrees G b k L x a r p⟩

def readAt (valid : Good G b k L) (q : query G b k L = some x)
    (a : Address V) (r : Request V) (path : Reach G b k L x a r) (large : ¬r.small) :
    {d // Lookup.read (Lookup.pick G b k) L x a r = d} := by
  let z := visitAt G b k L x valid q a r path large
  refine ⟨match Sheet.storedPage z.val.ready with
    | .error j => .error (some j)
    | .ok M => .ok M, ?_⟩
  conv => lhs; rw [Lookup.read,z.property]
  rw [(Lookup.picked z.property).storedPage_eq]
  simp only [Option.map_some]
  cases (Sheet.input z.val.ready).source.prepare <;> rfl

end Polylog.Fund.Compute

namespace Polylog.Fund.Compute
open Work Shared Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

abbrev Result (V : Type) := Except (Fault V (Option ℕ)) (Blueprint V)

attribute [local irreducible] Model.run Schedule.Source.prepare Lookup.pick

def walkAt (valid : Good G b k L) (q : query G b k L = some x) :
    (n : ℕ) → (a : Address V) → (r : Request V) → Reach G b k L x a r →
    {d : Result V // Reader.walk (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
        n a r = d}
  | 0, _, _, _ => ⟨.ok .leaf,by rw [Reader.walk]⟩
  | n+1, a, r, path => by
    by_cases small : r.small
    · exact ⟨.ok .leaf,by rw [Reader.walk,ite_eq_left small]⟩
    let d := readAt G b k L x valid q a r path small
    cases e : d.val with
    | error err =>
      exact ⟨.error ⟨a,r,err⟩,by rw [Reader.walk,ite_eq_right small,d.property.trans e]⟩
    | ok page =>
      let child (t : Ticket V) : Result V :=
        if mem : t ∈ page.tickets then
          (walkAt valid q n (t::a) (page.request (Machine.plan G b k) t)
            (.step path small (d.property.trans e) mem)).val
        else .ok .leaf
      refine ⟨match scan Blueprint.leaf child page.tickets with
        | .error fault => .error fault
        | .ok f => .ok (page.merge f), ?_⟩
      rw [Reader.walk,ite_eq_right small,d.property.trans e]
      let old (t : Ticket V) : Result V :=
        Reader.walk (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
          n (t::a) (page.request (Machine.plan G b k) t)
      have eq : scan Blueprint.leaf old page.tickets = scan Blueprint.leaf child page.tickets := by
        apply scan_congr
        intro t mem
        dsimp only [child]
        rw [dite_eq_left mem]
        exact (walkAt valid q n (t::a) _ (.step path small (d.property.trans e) mem)).property
      dsimp only
      unfold old at eq
      rw [eq]
      cases scan Blueprint.leaf child page.tickets <;> rfl

end Polylog.Fund.Compute
