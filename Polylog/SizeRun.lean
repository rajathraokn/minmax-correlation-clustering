import Polylog.WindowRun
import Polylog.SavedBits

/-! One encoded padding set and two vertex names suffice for a window, independently of the size of the joint metric. -/

namespace Polylog.Exact.SizeBits
open Compile Shared.LP Work Fund Fund.Sheet
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
open UnitBox (Word)
open ScaleInput (node)
open Fund.Packed (bufferWord bufferLimit capture)
attribute [local irreducible] Model.run jointAnswer Samples.offset

section
def pairLimit (p q : ℕ) := 2*p+1+q
def packLimit (p q r : ℕ) := 2*p+2*q+r+2

theorem pair_size {x y : Word} {p q : ℕ} (a : x.length ≤ p) (b : y.length ≤ q) :
    (pairBits (x,y)).length ≤ pairLimit p q := by
  rw [pairBits_length,pairLimit]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a) _) b

theorem pack_size {x y z : Word} {p q r : ℕ} (a : x.length ≤ p) (b : y.length ≤ q)
    (c : z.length ≤ r) : (pack x y z).length ≤ packLimit p q r := by
  rw [length_pack,packLimit]
  omega

def tagLimit (n : ℕ) := pairLimit (ScaleInput.bagBound n n) (pairLimit n n)

variable {V : Type} [LinearOrder V] [Fintype V]

theorem tag_size (p : V × V) (s : Finset V) :
    (WindowBits.tag p s).length ≤ tagLimit (Fintype.card V) :=
  pair_size (FlatNet.domain_size le_rfl s)
    (pair_size (ScaleInput.node_length p.1) (ScaleInput.node_length p.2))

theorem window_tag_size {D : Sheet V} {A : Scale} {r : Request V} {P : Plan V}
    {h : D.Ready A r P} {j : ℕ} (live : D.active A r j) (w : Window h j) :
    (WindowBits.windowTag live w).length ≤ tagLimit (Fintype.card V) :=
  tag_size _ _
end

/-! Bound both candidate children by the current journal length. Neither a successful descent nor a separate induction on the child is needed. -/

section
def tapeLimit (A : Scale) (n e m : ℕ) :=
  bufferLimit n m (Compute.Good.tapeBits A n e)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (valid : Compute.Good G b k L) (full : G.verts = Finset.univ) (budget : k ≤ Units.hi G)
    (path : Track G b k L x a r u) {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j)

include valid full budget path

theorem parent_size :
    let A := chooseScale G.verts.card b
    (bufferWord (capture u.data.tape)).length ≤
      tapeLimit A (Fintype.card V) (Units.endDigits G (graph node G).length) L.length :=
  Fund.Packed.buffer_length (valid.tape_bits (LevelBits.graph_height node G) full budget path)
    path.supported.loaded.1

include live

theorem old_size :
    let A := chooseScale G.verts.card b
    (bufferWord (capture (oldTape u.ready live))).length ≤
      tapeLimit A (Fintype.card V) (Units.endDigits G (graph node G).length) L.length :=
  (OldBits.child_size u.ready live).trans (parent_size valid full budget path)

theorem window_size (w : Window u.ready j) :
    let A := chooseScale G.verts.card b
    (bufferWord (capture (w.tape live))).length ≤
      tapeLimit A (Fintype.card V) (Units.endDigits G (graph node G).length) L.length :=
  Fund.Packed.buffer_length
    (valid.window_bound (LevelBits.graph_height node G) full budget path live w)
    ((finish_le u.ready live).trans path.supported.loaded.1)
end

/-! Count the quota in binary. The width is a unit fraction, so its lower bound controls the denominator directly. -/

section
def quotaLimit (A : Scale) := 2*A.L+1
def configLimit (A : Scale) :=
  packLimit (quotaLimit A) (Dense.fieldBits (A.L*(A.ν+150))) A.L

variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j)
include h

omit [LinearOrder V] in
theorem quota_size (i : ℕ) :
    ((D.frame A).s A i).bits.length ≤ quotaLimit A := by
  have v : (D.frame A).Valid A := h.align.params
  have le : (D.frame A).s A i ≤ 2^(2*A.L) :=
    (v.small i).trans (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans v.bound))
  rw [Nat.size_eq_bits_len,Nat.size_le,quotaLimit]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

include a

theorem level_size : j.bits.length ≤ A.L := by
  have v : (D.frame A).Valid A := h.align.params
  exact (WordList.Indices.bits_length_le j).trans
    ((a.1.trans_eq h.align.rem.symm).trans (v.depth.trans v.params.depth))

theorem config_size [Fintype V] (p : UnitFraction r.τ) :
    (SupplyBits.config D A r j).length ≤ configLimit A := by
  have unit : UnitFraction (Sheet.widthAt r j) := by
    have hp := p.divide (((2:ℕ)^24)^(j+1)) (by positivity)
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hp
    exact hp
  have ht := unit.height (Z := A.Z) (h.radius_bound a) h.align.params.params.z_digits
  exact pack_size (quota_size h (j+1)) (Dense.scalar_size ht)
    (WordList.Indices.bits_length_le A.L)
end

/-! Size of the actual word supplied to the level solver and to the two child machines. Use the same estimate throughout a sweep of a fixed journal. -/

section
def queryLimit (A : Scale) (n g e m : ℕ) :=
  let env := packLimit g (Dense.fieldBits e) (pairLimit (EventBits.routeLimit A) A.L)
  let src := packLimit (configLimit A) A.P (tapeLimit A n e m)
  packLimit env src (pairLimit (EventBits.journalLimit A n m) (quotaLimit A))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (valid : Compute.Good G b k L) (full : G.verts = Finset.univ) (budget : k ≤ Units.hi G)
    (path : Track G b k L x a r u) {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j)

include valid full budget path live

theorem query_size :
    let A := chooseScale G.verts.card b
    let g := (graph node G).length
    (QueryBits.input L u j).length ≤
      queryLimit A (Fintype.card V) g (Units.endDigits G g) L.length := by
  let A := chooseScale G.verts.card b
  have c := Dense.scalar_size ((LevelBits.graph_height node G).budget budget)
  have route := EventBits.route_size (choose_valid valid.size valid.positive) u.ready.path
  have env := pack_size (le_refl (graph node G).length) c
    (pair_size route (level_size u.ready live))
  have src := pack_size (config_size u.ready live path.fraction)
    (WordList.Indices.bits_length_le A.P) (parent_size valid full budget path)
  exact pack_size env src (pair_size (EventBits.journal_size valid) (quota_size u.ready j))

theorem window_input_size (w : Window u.ready j) :
    let A := chooseScale G.verts.card b
    let g := (graph node G).length
    let n := Fintype.card V
    (pairBits (QueryBits.input L u j,WindowBits.windowTag live w)).length ≤
      pairLimit (queryLimit A n g (Units.endDigits G g) L.length) (tagLimit n) :=
  pair_size (query_size valid full budget path live) (window_tag_size live w)
end

end Polylog.Exact.SizeBits
