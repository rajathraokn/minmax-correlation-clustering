import Polylog.WalkAt

/-! A failed read specifies exactly one forest to save. -/
namespace Polylog.Fund.Compute
open Work Shared Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

abbrev State (V : Type) := Journal × Shelf V × EventLog V
abbrev Thin (V : Type) := Package V ⊕ EventLog V

def dropProofData : Package V ⊕ State V → Thin V
  | .inl out => .inl out
  | .inr s => .inr s.2.2

abbrev Traced (y : Result V) :=
  ∀ (J : Journal) (S : Shelf V), (referenceStore G b k).trace G b k (J,S,L) x = y

abbrev Agrees (y : Thin V) :=
  ∀ (J : Journal) (S : Shelf V), dropProofData ((referenceStore G b k).step G b k (J,S,L)) = y

attribute [local irreducible] Model.run Schedule.Source.prepare Reader.walk Lookup.pick

def traceAt (valid : Good G b k L) (q : query G b k L = some x) :
    {d // Traced G b k L x d} :=
  let r := Store.root G b k x
  let d := walkAt G b k L x valid q r.k [] r .start
  ⟨d.val,fun _ _ => d.property⟩

theorem failedAt (valid : Good G b k L) (q : query G b k L = some x)
    (e : Fault V (Option ℕ)) (fail : Traced G b k L x (.error e)) :
    Reach G b k L x e.atPath e.need ∧ ¬e.need.small := by
  obtain ⟨J,S,h⟩ := valid.memory
  have p := (reference_local G b k valid.size valid.positive).outcome valid.size h (x := x) q
  rw [fail J S] at p
  exact ⟨p.1,p.2.1⟩

def commitAt (valid : Good G b k L) (q : query G b k L = some x)
    (e : Fault V (Option ℕ)) (fail : Traced G b k L x (.error e)) :
    {l // ∀ J S, ((referenceStore G b k).commit (J,S,L) x e).2.2 = l} := by
  have p := failedAt G b k L x valid q e fail
  let z := visitAt G b k L x valid q e.atPath e.need p.1 p.2
  refine ⟨L.save z.val.owner (z.val.patch (e.reason.getD 0)),?_⟩
  intro J S
  let D := (Lookup.notebook G b k (Lookup.pick G b k)).registry
  change (D.update (S,L) x e).2.2 = _
  have hit : D.lookup (S,L) x e.atPath e.need = some z.val := z.property
  rw [Registry.update,hit]
  rfl

def pack (d : Blueprint V) : Package V :=
  ⟨L.latest none,(chooseScale G.verts.card b).meshSize,d⟩

def stepAt (valid : Good G b k L) : {y // Agrees G b k L y} := by
  cases q : query G b k L with
  | none =>
    refine ⟨.inl (pack G b L .leaf),?_⟩
    intro J S
    have eq : (referenceStore G b k).query G k (J,S,L) = none := q
    rw [Store.step,eq]
    rfl
  | some x =>
    let z := traceAt G b k L x valid q
    have eq (J S) : (referenceStore G b k).query G k (J,S,L) = some x := q
    cases t : z.val with
    | ok d =>
      refine ⟨.inl (pack G b L d),?_⟩
      intro J S
      rw [Store.step,eq J S]
      dsimp only
      rw [(z.property J S).trans t]
      rfl
    | error e =>
      let w := commitAt G b k L x valid q e (fun J S => (z.property J S).trans t)
      refine ⟨.inr w.val,?_⟩
      intro J S
      rw [Store.step,eq J S]
      dsimp only
      rw [(z.property J S).trans t]
      exact congrArg Sum.inr (w.property J S)

end Polylog.Fund.Compute

namespace Polylog.Fund.Compute
open Work Shared Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

attribute [local irreducible] Model.run Reader.walk Lookup.pick Store.step

theorem preserves (valid : Good G b k L) {K : EventLog V} (next : Agrees G b k L (.inr K)) :
    Good G b k K := by
  obtain ⟨J,S,h⟩ := valid.memory
  have inv := (reference_local G b k valid.size valid.positive).pass valid.size h
  have eq := next J S
  cases t : (referenceStore G b k).step G b k (J,S,L) with
  | inl out => rw [t] at eq; contradiction
  | inr s =>
    rw [t] at inv eq
    have e : s.2.2 = K := Sum.inr.inj eq
    subst K
    exact ⟨valid.size,valid.positive,s.1,s.2.1,inv.1⟩

abbrev Runs (n : ℕ) (out : Option (Package V)) :=
  ∀ (J : Journal) (S : Shelf V), drive ((referenceStore G b k).step G b k) n (J,S,L) = out

theorem stop {o : Package V} (next : Agrees G b k L (.inl o)) (n : ℕ) :
    Runs G b k L (n+1) (some o) := by
  intro J S
  have eq := next J S
  rw [drive]
  cases t : (referenceStore G b k).step G b k (J,S,L) with
  | inl out => rw [t] at eq; exact congrArg some (Sum.inl.inj eq)
  | inr s => rw [t] at eq; contradiction

theorem restart {K : EventLog V} (next : Agrees G b k L (.inr K)) {n : ℕ}
    {out : Option (Package V)} (tail : Runs G b k K n out) : Runs G b k L (n+1) out := by
  intro J S
  have eq := next J S
  rw [drive]
  cases t : (referenceStore G b k).step G b k (J,S,L) with
  | inl o => rw [t] at eq; contradiction
  | inr s =>
    rw [t] at eq
    have e : s.2.2 = K := Sum.inr.inj eq
    subst K
    exact tail s.1 s.2.1

def driveAt : (n : ℕ) → (L : EventLog V) → Good G b k L →
    {out // Runs G b k L n out}
  | 0, _, _ => ⟨none, fun _ _ => rfl⟩
  | n+1, L, valid => by
    let y := stepAt G b k L valid
    cases t : y.val with
    | inl o => exact ⟨some o,stop G b k L (fun J S => (y.property J S).trans t) n⟩
    | inr K =>
      have next : Agrees G b k L (.inr K) := fun J S => (y.property J S).trans t
      let z := driveAt n K (preserves G b k L valid next)
      exact ⟨z.val,restart G b k L next z.property⟩

def packageAt (sz : 0 < G.verts.card) (pos : 0 < b) :
    {d // (referenceStore G b k).package G b k = d} :=
  let v : Good G b k [] := ⟨sz,pos,Journal.start,Shelf.empty,(reference_local G b k sz pos).init⟩
  let z := driveAt G b k (chooseScale G.verts.card b).fuel [] v
  ⟨z.val.getD ⟨.empty,0,.leaf⟩,congrArg (fun w : Option (Package V) =>
    w.getD ⟨.empty,0,.leaf⟩) (z.property Journal.start Shelf.empty)⟩

end Polylog.Fund.Compute
