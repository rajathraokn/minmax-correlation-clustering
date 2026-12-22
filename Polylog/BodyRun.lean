import Polylog.DealRun

/-! At a nonempty node spend one unit on the incoming demand. All old calls and every adaptive remaining-set round fit in the balance. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)

section
variable {V J : Type} [DecidableEq V] (P : Plan V) (D : Page V)

def body (q : Follow J V) (U : Finset V) (s : Ledger V) :=
  let B := Blueprint.blank D
  chain (gather (fun j => q (.old j) (B.domain U j)) (B.oldList U) s)
    (fun z => run (choose P D q U z.1) U z.2)

theorem body_ok {M : Model J V} (same : M.verts = P.G.verts) (q : Follow J V)
    (prior : ℕ → Finset V → Bare.Job V) (new : New V (Bare.Job V))
    (earlier : ℕ → Finset V → Count V) (later : New V (Count V))
    (go : ∀ j X, Grows (prior j X)) (gn : ∀ j c v i X, Grows (new j c v i X))
    (old : ∀ j X, X ⊆ M.verts → Meets M (q (.old j) X) (prior j X) (earlier j X))
    (fresh : FreshOk D M q new later) {U : Finset V} (sub : U ⊆ M.verts)
    (pos : U.Nonempty) (s : Ledger V) (cap : Below (Bare.node P D prior new U s).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (body P D q U s) (Bare.node P D prior new U s)
      (Tally.mass M.verts (Tally.node P D prior new earlier later U) s - 1) := by
  let B := Blueprint.blank D
  let g := fun j => prior j (B.domain U j)
  let c := fun j => earlier j (B.domain U j)
  let qs := fun j => q (.old j) (B.domain U j)
  let z := Bare.collect g (B.oldList U) s
  let play := Bare.pick P D new U z.1
  let bill := Tally.pick P D new later U z.1
  have monotone := Tally.grows_pick P D new gn U z.1
  have bound : Below z.2 M.bound := (Tally.grows_loop play monotone U.card U z.2).trans cap
  have first := gather_ok (M := M) (q := qs) (g := g) (c := c) (fun j => go j _)
    (fun j => old j _ (inter_subset_left.trans sub)) (B.oldList U) s bound
  have tail := run_ok monotone (choose_ok P D gn fresh U z.1) sub z.2 cap
  have both := first.then_do (k := fun t => run (choose P D q U t.1) U t.2) tail
  refine both.relax ?_
  have incl : U ⊆ P.G.verts := same ▸ sub
  rw [same,Tally.mass_node P D _ _ _ _ incl s]
  change Tally.mass P.G.verts (Tally.batch g c (B.oldList U)) s +
    Tally.mass P.G.verts (Tally.rounds play bill U.card U) z.2 ≤
    U.card + Tally.mass P.G.verts (Tally.batch g c (B.oldList U)) s +
      Tally.mass P.G.verts (Tally.rounds play bill U.card U) z.2 - 1
  have h := card_pos.mpr pos
  omega
end

/-! Reuse the page merge convention only in the proof. The actual solver requests the ticket at its local index, even if the answer will be a fallback leaf. -/

section
variable {V J : Type} [DecidableEq V] (P : Plan V) (D : Page V)

theorem merge_ok {M : Model J V} (same : M.verts = P.G.verts) (q : Follow J V)
    (f : Ticket V → Blueprint V)
    (ok : ∀ t X, X ⊆ M.verts → Meets M (q t X) (Bare.run P (f t) X) (Tally.count P (f t) X))
    {U : Finset V} (sub : U ⊆ M.verts) (pos : U.Nonempty) (s : Ledger V)
    (cap : Below (Bare.run P (D.merge f) U s).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (body P D q U s) (Bare.run P (D.merge f) U s)
      (Tally.mass M.verts (Tally.count P (D.merge f) U) s - 1) := by
  rw [Page.merge,Bare.run] at cap
  rw [Page.merge,Bare.run,Tally.count]
  refine body_ok P D same q _ _ _ _ (fun j X => Tally.grows_run P _ X)
    (fun j c v i X => Tally.grows_run P _ X) (fun j => ok (.old j)) ?_ sub pos s cap
  intro j c i X h
  have nodup : (opponents (D.T.F j) c).Nodup := List.nodup_dedup _
  dsimp only
  rw [List.get_idxOf nodup]
  exact ok (.window j c i.1.val i.2) X h
end

end Polylog.Fund.Replay
