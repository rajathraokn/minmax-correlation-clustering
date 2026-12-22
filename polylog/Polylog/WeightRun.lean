import Polylog.TallyRun
import Polylog.Traversal

/-! Allocate one unit per current vertex and the old child allowances only once. The entire remaining-set loop is covered by its own fresh deposits. -/

namespace Polylog.Fund.Tally
open Finset Anchor Windows Shared
open Bare (Job collect)

section
variable {V : Type} [DecidableEq V] (P : Plan V) (D : Page V)

def node (prior : ℕ → Finset V → Job V) (new : ℕ → V → V → ℕ → Finset V → Job V)
    (earlier : ℕ → Finset V → Count V) (later : ℕ → V → V → ℕ → Finset V → Count V)
    (U : Finset V) (s : Ledger V) (v : V) :=
  let M := Blueprint.blank D
  let g := fun j => prior j (M.domain U j)
  let c := fun j => earlier j (M.domain U j)
  let z := collect g (M.oldList U) s
  reserve U 1 v + batch g c (M.oldList U) s v +
    rounds (Bare.pick P D new U z.1) (pick P D new later U z.1) U.card U z.2 v

theorem node_bound (valid : (Blueprint.blank D).Valid P)
    (prior : ℕ → Finset V → Job V) (new : ℕ → V → V → ℕ → Finset V → Job V)
    (earlier : ℕ → Finset V → Count V) (later : ℕ → V → V → ℕ → Finset V → Count V)
    (old : ∀ j X, Funded P (prior j X) (earlier j X) (reserve X (2^(D.T.m-(j+1)))))
    (fresh : ∀ j c (i : Table.Index (D.T.F j) c × ℕ) X,
      let v := (opponents (D.T.F j) c).get i.1
      Funded P (new j c v i.2 X) (later j c v i.2 X) (reserve X P.R))
    (U : Finset V) :
    Funded P (Bare.node P D prior new U) (node P D prior new earlier later U)
      (reserve U (2^D.T.m)) := by
  intro s v
  let M := Blueprint.blank D
  let g := fun j => prior j (M.domain U j)
  let c := fun j => earlier j (M.domain U j)
  let l := M.oldList U
  let z := collect g l s
  let play := Bare.pick P D new U z.1
  let bill := pick P D new later U z.1
  have nd : l.Nodup := List.Nodup.filter _ List.nodup_range
  have cost := allocation (m := D.T.m) (U := U) (X := M.domain U) nd
    (fun _ hj => valid.depth_lt hj) (fun _ _ => inter_subset_left) v
  change reserve U 1 v + requests (oldCost D.T.m (M.domain U)) l v ≤ reserve U (2^D.T.m) v at cost
  have first := batch_bound (P := P) (g := g) (c := c) (l := l)
    (need := oldCost D.T.m (M.domain U)) (fun j _ => old j _) s v
  have rest := rounds_bound P play bill (pick_bound P D new later fresh U z.1) U.card U z.2 v
  change reserve U 1 v + batch g c l s v + rounds play bill U.card U z.2 v + P.R * s.entries v ≤
    reserve U (2^D.T.m) v + P.R * (Rounds.run play U.card U z.2).2.entries v
  change batch g c l s v + P.R * s.entries v ≤
    requests (oldCost D.T.m (M.domain U)) l v + P.R * z.2.entries v at first
  omega
end

/-! Every possible request is charged at the depth encoded by its ticket. A missing ticket uses a leaf and works at any depth. -/

section
variable {V : Type} [DecidableEq V] (P : Plan V)

def count : Blueprint V → Finset V → Count V
  | .leaf, U => fun _ => reserve U 1
  | .branch D old fresh, U =>
    node P D (fun j => Bare.run P (old j)) (fun j c v i => Bare.run P (fresh j c v i))
      (fun j => count (old j)) (fun j c v i => count (fresh j c v i)) U

def Safe (m : ℕ) (d : Blueprint V) :=
  ∀ U, Funded P (Bare.run P d U) (count P d U) (reserve U (2^m))

theorem leaf (m : ℕ) : Safe P m .leaf := by
  intro U s v
  change reserve U 1 v + P.R * s.entries v ≤ reserve U (2^m) v + P.R * s.entries v
  apply Nat.add_le_add_right
  unfold reserve
  split
  · exact Nat.pow_pos (by decide)
  · exact le_rfl

theorem merge {D : Page V} (valid : (Blueprint.blank D).Valid P) (f : Ticket V → Blueprint V)
    (child : ∀ t, Safe P (D.request P t).m (f t)) :
    Safe P D.T.m (D.merge f) := by
  intro U
  rw [Page.merge,Bare.run,count]
  refine node_bound P D valid _ _ _ _ (fun j X => child (.old j) X) ?_ U
  intro j c i X
  have nodup : (opponents (D.T.F j) c).Nodup := List.nodup_dedup _
  have ok := child (.window j c i.1.val i.2) X
  rw [Page.request_window D P j c i] at ok
  dsimp only
  rw [List.get_idxOf nodup]
  exact ok
end

/-! The successful reader gives the invariant for all stored subtrees, including the fallback leaf. This uses no additional call-count or oracle hypothesis. -/

section
theorem fallback {I X E : Type} [DecidableEq I] {x : X} {g : I → Except E X}
    {l : List I} {f : I → X} (ok : scan x g l = .ok f) {i : I} (absent : i ∉ l) :
    f i = x := by
  induction l generalizing f with
  | nil => simp only [scan,Except.ok.injEq] at ok; subst f; rfl
  | cons j l ih =>
    rw [scan] at ok
    cases a : g j with
    | error => simp [a] at ok
    | ok y =>
      cases b : scan x g l with
      | error => simp [a,b] at ok
      | ok z =>
        simp only [a,b,Except.ok.injEq] at ok
        subst f
        change (if i = j then y else z i) = x
        rw [ite_eq_right (show i ≠ j from fun e => absent (List.mem_cons.mpr (.inl e)))]
        exact ih b (fun h => absent (List.mem_cons_of_mem _ h))

variable {V E : Type} [DecidableEq V] {P : Plan V} {read : Reader V E} {root : Request V}

theorem walk (ok : Reader.Valid P read root) (n : ℕ) {path : Address V} {r : Request V}
    (reach : Reader.Reach P read root path r) :
    ∀ d, Reader.walk P read n path r = .ok d → Safe P r.m d := by
  induction n generalizing path r with
  | zero =>
    intro d h
    rw [Reader.walk] at h
    cases h
    exact leaf P _
  | succ n ih =>
    rw [Reader.walk]
    split
    next small =>
      intro d h
      cases h
      exact leaf P _
    next large =>
      cases hit : read path r with
      | error => intro d h; contradiction
      | ok D =>
        have page := ok.page _ _ reach large D hit
        dsimp only
        cases run : scan Blueprint.leaf (fun t => Reader.walk P read n (t::path) (D.request P t)) D.tickets with
        | error => intro d h; contradiction
        | ok f =>
          intro d h
          cases h
          rw [page.depth]
          refine merge P page.valid f (fun t => ?_)
          by_cases mem : t ∈ D.tickets
          · exact ih (.step reach large hit mem) _ (scan_success run _ mem)
          · rw [fallback run mem]
            exact leaf P _
end

end Polylog.Fund.Tally
