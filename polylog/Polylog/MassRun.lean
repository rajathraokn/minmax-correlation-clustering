import Polylog.GrowRun

/-! Use the sum of the pointwise counts as the budget for a stack machine. Split the sum at the actual ledger of each child. No second definition of the call count is needed. -/

namespace Polylog.Fund.Tally
open Finset Anchor Windows Shared
open Bare (Job collect)

section
variable {V I : Type} (S : Finset V)

def mass (c : Count V) (s : Ledger V) : ℕ := ∑ v ∈ S, c s v

theorem mass_batch (g : I → Job V) (c : I → Count V) (i : I) (l : List I) (s : Ledger V) :
    mass S (batch g c (i::l)) s =
    mass S (c i) s + mass S (batch g c l) (g i s).2 := by
  simp only [mass,batch,sum_add_distrib]

theorem mass_loop (play : Rounds.Step V (Ledger V)) (c : Finset V → Count V)
    (n : ℕ) {Z : Finset V} (nz : Z.card ≠ 0) (s : Ledger V) :
    mass S (rounds play c (n+1) Z) s =
    mass S (c Z) s + mass S (rounds play c n (Rounds.rest Z (play Z s).1)) (play Z s).2 := by
  simp only [mass,rounds,nz,ite_false,sum_add_distrib]

theorem mass_unit [DecidableEq V] {U : Finset V} (sub : U ⊆ S) :
    ∑ v ∈ S, reserve U 1 v = U.card := by
  rw [← sum_subset sub (f := reserve U 1) (fun _ _ h => ite_eq_right h)]
  calc
    _ = ∑ _v ∈ U, (1 : ℕ) := sum_congr rfl fun _ h => ite_eq_left h
    _ = _ := by simp
end

/-! Only nonempty calls have to be pushed. One unit of their mass pays for the demand itself and all remaining units are available for their children. -/

section
variable {V : Type} [DecidableEq V] (P : Plan V)

theorem mass_node (D : Page V) (prior : ℕ → Finset V → Job V)
    (new : ℕ → V → V → ℕ → Finset V → Job V) (earlier : ℕ → Finset V → Count V)
    (later : ℕ → V → V → ℕ → Finset V → Count V)
    {U : Finset V} (sub : U ⊆ P.G.verts) (s : Ledger V) :
    let M := Blueprint.blank D
    let g := fun j => prior j (M.domain U j)
    let c := fun j => earlier j (M.domain U j)
    let z := collect g (M.oldList U) s
    mass P.G.verts (node P D prior new earlier later U) s =
      U.card + mass P.G.verts (batch g c (M.oldList U)) s +
      mass P.G.verts (rounds (Bare.pick P D new U z.1)
        (pick P D new later U z.1) U.card U) z.2 := by
  simp only [mass,node,sum_add_distrib,mass_unit P.G.verts sub]

theorem card_le_mass (d : Blueprint V) {U : Finset V} (sub : U ⊆ P.G.verts) (s : Ledger V) :
    U.card ≤ mass P.G.verts (count P d U) s := by
  cases d with
  | leaf => exact (mass_unit P.G.verts sub).ge
  | branch D old fresh =>
    rw [count,mass_node P D _ _ _ _ sub s]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem mass_pos (d : Blueprint V) {U : Finset V} (sub : U ⊆ P.G.verts)
    (pos : U.Nonempty) (s : Ledger V) : 0 < mass P.G.verts (count P d U) s :=
  (card_pos.mpr pos).trans_le (card_le_mass P d sub s)
end

end Polylog.Fund.Tally
