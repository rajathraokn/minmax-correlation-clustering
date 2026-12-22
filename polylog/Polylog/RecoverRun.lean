import Polylog.ResumeRun
import Polylog.Executable

/-! The cubic clock bounds just the number of replay transitions. Every suspended job contributes one frame. The total number of saved replies is bounded using the same clock. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)
open Work
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
def ticks (n : ℕ) := 2 * (n * (8*n * (2*n+1))) + 1

variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E) (root : Request V)

def stateAt (i : ℕ) :=
  (Dialogue.tick (solveJob P read))^[i] (Dialogue.start (beginJob P root))

def recover : V → ℕ :=
  match stateAt P read root (ticks P.G.verts.card) with
  | .inl out => out.1
  | .inr _ => fun _ => 0

variable {P read root} {d : Blueprint V}

theorem bounded (ne : P.G.verts.Nonempty)
    (success : Reader.walk P read root.k [] root = .ok d) (i : ℕ) :
    Dialogue.cells (stateAt P read root i) ≤ 1 + i ∧
    ∀ p ∈ Dialogue.stack (stateAt P read root i),
      Dialogue.Fits (proper P read root (resultOf P d).2) p := by
  obtain ⟨_,_,p⟩ := root_covers ne success
  exact ⟨Dialogue.cells_run _ _ i,((Dialogue.initial (root_proper ne success) p).iterate i).fits⟩

theorem recover_eq (ne : P.G.verts.Nonempty)
    (success : Reader.walk P read root.k [] root = .ok d)
    (vol : Tally.volume P d ≤ P.G.verts.card * (8*P.G.verts.card * (2*P.G.verts.card+1))) :
    recover P read root = Blueprint.extract P d := by
  have time : 2 * (Tally.volume P d - 1) + 1 ≤ ticks P.G.verts.card :=
    Nat.succ_le_succ (Nat.mul_le_mul_left 2 ((Nat.sub_le ..).trans vol))
  have done : stateAt P read root (ticks P.G.verts.card) = .inl (resultOf P d) :=
    finish ne success time
  rw [recover,done]
  exact Bare.extract_eq P d
end

/-! A terminal trial either has no root answer or has a successful walk. Its final input journal determines the reader in either case. The shelf and the accounting journal are used only by the invariant. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

noncomputable def fromLog : Option (V → ℕ) :=
  (Compute.query G b k L).map fun x =>
    recover (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x) (Store.root G b k x)

variable {G b k} {s : Compute.State V} {x : RootPoint V} {d : Blueprint V}

theorem fromLog_some (pos : 0 < G.verts.card) (hb : 0 < b)
    (inv : (referenceStore G b k).inv s)
    (query : (referenceStore G b k).query G k s = some x)
    (trace : (referenceStore G b k).trace G b k s x = .ok d) :
    fromLog G b k s.2.2 = some (Blueprint.extract (Machine.plan G b k) d) := by
  have q : Compute.query G b k s.2.2 = some x := query
  rw [fromLog,q,Option.map_some]
  apply congrArg some
  let P := Machine.plan G b k
  let r := Store.root G b k x
  let read := Lookup.read (Lookup.pick G b k) s.2.2 x
  have walked : Reader.walk P read r.k [] r = .ok d := trace
  exact recover_eq (P := P) (Finset.card_pos.mp pos) walked (Tally.graph_bound pos hb inv query trace)

theorem terminal (pos : 0 < G.verts.card) (hb : 0 < b)
    (inv : (referenceStore G b k).inv s)
    (done : (referenceStore G b k).step G b k s =
      .inl ((referenceStore G b k).package G b k)) :
    fromLog G b k s.2.2 = Exact.VerdictBits.test G b k := by
  let C := referenceStore G b k
  have eq := Exact.VerdictBits.root_eq done
  rw [Exact.VerdictBits.test,Package.test,eq]
  change C.step G b k s = .inl (C.package G b k) at done
  rw [Store.step] at done
  cases query : C.query G k s with
  | none =>
    have q : Compute.query G b k s.2.2 = none := query
    rw [fromLog,q]
    rfl
  | some x =>
    have q : Compute.query G b k s.2.2 = some x := query
    rw [query] at done
    dsimp only at done
    cases trace : C.trace G b k s x with
    | error => rw [trace] at done; contradiction
    | ok page =>
      rw [trace] at done
      have h : (referenceStore G b k).package G b k = C.pack s page :=
        (Sum.inl.inj done).symm
      rw [q,h]
      exact fromLog_some pos hb inv query trace
end

/-! The budget driver chooses an index before label recovery. Running the selected trial once more and replaying its final log suffices even for tests without a monotonicity proof. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b : ℕ}

theorem bindChosen {A B : Type} {chosen : Option A} {f g : A → Option B}
    (ok : ∀ i, chosen = some i → f i = g i) : chosen.bind f = chosen.bind g := by
  cases chosen with
  | none => rfl
  | some i => exact ok i rfl

attribute [local irreducible] Budget.run Store.package Store.step Exact.VerdictBits.test fromLog

theorem solver (pos : 0 < G.verts.card) (hb : 0 < b) (choice : Option ℕ)
    (same : choice.bind (Exact.VerdictBits.test G b) =
      Budget.run (Exact.VerdictBits.test G b) (Units.hi G))
    (logs : ℕ → EventLog V)
    (ok : ∀ k, choice = some k → ∃ s : Compute.State V,
      s.2.2 = logs k ∧ (referenceStore G b k).inv s ∧
        (referenceStore G b k).step G b k s =
          .inl ((referenceStore G b k).package G b k)) :
    choice.bind (fun k => fromLog G b k (logs k)) = Fund.solve G b hb := by
  have price : Budget.run (Exact.VerdictBits.test G b) (Units.hi G) = Fund.solve G b hb := by
    rw [Fund.solve_eq,referenceSolve,Store.solve,ite_eq_right pos.ne',Exact.VerdictBits.test]
    rfl
  refine Eq.trans ?_ (same.trans price)
  apply bindChosen
  intro k hit
  obtain ⟨s,e,inv,done⟩ := ok k hit
  have certified := terminal (G := G) (b := b) (k := k) (s := s) pos hb inv done
  exact (congrArg (fromLog G b k) e.symm).trans certified
end

end Polylog.Fund.Replay
