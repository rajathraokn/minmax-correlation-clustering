import Polylog.GraphFirst

/-! The canonical vertex name is its rank in the ordered universe.
Bound all fields directly by vertex count and the input bit height. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith

def bagBound (n w : ℕ) := n*(2*w+2)
def weightBound (n q : ℕ) := 2*n+1 + (2*Dense.fieldBits q+1 + Dense.fieldBits q)
def siteBound (n q : ℕ) := 2*n+1 + (2*bagBound n (weightBound n q)+1 + bagBound n n)
def graphBound (n q : ℕ) := bagBound n (siteBound n q)

variable {V : Type} [LinearOrder V]

theorem set_size (l : Finset V) (w : V → Word) {n b : ℕ} (size : l.card ≤ n)
    (bound : ∀ i ∈ l, (w i).length ≤ b) : (setKey w l).length ≤ bagBound n b := by
  have h := UnitBox.fields_length (L := b) (l.sort.map w) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact bound i ((Finset.mem_sort ..).mp hi))
  rw [Fund.Packed.fields_eq,List.length_map,Finset.length_sort] at h
  exact h.trans (Nat.mul_le_mul_right _ size)

variable [Fintype V]

def node (v : V) := (Finset.univ.sort.idxOf v).bits

theorem node_injective : Function.Injective (node (V := V)) :=
  fun _ _ h => rank_inj (order := (Finset.univ : Finset V).sort (· ≤ ·))
    (fun _ => by simp) (bits_injection h)

theorem node_length (v : V) : (node v).length ≤ Fintype.card V := by
  have bound : Finset.univ.sort.idxOf v ≤ Fintype.card V := by
    calc
      _ ≤ ((Finset.univ : Finset V).sort (· ≤ ·)).length := List.idxOf_le_length
      _ = Fintype.card V := by rw [Finset.length_sort,Finset.card_univ]
  rw [node,Nat.size_eq_bits_len,Nat.size_le]
  exact bound.trans_lt Nat.lt_two_pow_self

variable (G : Graph V) [DecidableRel G.hard] {q : ℕ}
    (input : Units.InputHeight G q) (full : G.verts = Finset.univ)
include input full

omit [DecidableRel G.hard] in
theorem weight_size (u v : V) :
    (weight node G u v).length ≤ weightBound G.verts.card q := by
  have h := input u (by simp [full]) v (by simp [full])
  rw [weight,pairBits_length,pairBits_length,weightBound,full,Finset.card_univ]
  have n := node_length v
  have p := Dense.scalar_size h.1
  have m := Dense.scalar_size h.2
  dsimp only
  omega

theorem site_size (u : V) : (site node G u).length ≤ siteBound G.verts.card q := by
  have e := set_size G.verts (weight node G u) le_rfl (fun v _ => weight_size G input full u v)
  have a (v : V) : (node v).length ≤ G.verts.card := by
    rw [full,Finset.card_univ]
    exact node_length v
  have h := set_size (G.verts.filter (G.hard u)) node (Finset.card_filter_le ..) (fun v _ => a v)
  have n := a u
  change (pairBits (node u,pairBits (setKey (weight node G u) G.verts,
    setKey node (G.verts.filter (G.hard u))))).length ≤ _
  rw [pairBits_length,pairBits_length,siteBound]
  dsimp only
  omega

theorem graph_size : (graph node G).length ≤ graphBound G.verts.card q :=
  set_size G.verts (site node G) le_rfl (fun u _ => site_size G input full u)

end Polylog.Exact.ScaleInput
