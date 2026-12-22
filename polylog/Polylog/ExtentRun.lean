import Polylog.HandleRun
import Polylog.SizeRun

/-! Level zero is active in every valid frame. Its width lower bound also bounds the denominator of the request radius, which is already known to be a unit fraction. -/

namespace Polylog.Exact.ExtentBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open VisitBits (desc)
open MarkBits (timeWord)
open Fund.Front (State Job expand pending failure step valid start)
open SizeBits (packLimit pairLimit pair_size pack_size tapeLimit parent_size)
open TaskBits (job fault job_eq)
open ScaleInput (bagBound)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
def descLimit (A : Scale) (n g e m : ℕ) :=
  let env := packLimit g (Dense.fieldBits e) (EventBits.routeLimit A)
  let src := pairLimit (Dense.fieldBits (A.L*(A.ν+150))) (tapeLimit A n e m)
  packLimit env src (EventBits.journalLimit A n m)

theorem radius_size {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) (p : UnitFraction r.τ) :
    (BinaryRational.encode r.τ).length ≤ Dense.fieldBits (A.L*(A.ν+150)) := by
  have v : (D.frame A).Valid A := h.align.params
  have live : D.active A r 0 := by
    refine ⟨Nat.zero_le _,?_⟩
    change 0 < (D.frame A).s A 0
    rw [v.zero,Frame.k]
    exact pow_pos (by decide) _
  have small : Sheet.widthAt r 0 ≤ r.τ := by
    rw [Sheet.widthAt,Schedule.rho,Plan.C]
    exact div_le_self h.align.rad.le (by norm_num)
  have lower := (h.radius_bound live).trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
  exact Dense.scalar_size (p.height lower v.params.z_digits)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem desc_size (good : Compute.Good G b k L) (full : G.verts = Finset.univ)
    (budget : k ≤ Units.hi G) (path : Track G b k L x a r u) :
    let g := (graph node G).length
    (desc L u).length ≤ descLimit (chooseScale G.verts.card b) (Fintype.card V) g
      (Units.endDigits G g) L.length := by
  have c := Dense.scalar_size ((LevelBits.graph_height node G).budget budget)
  have route := EventBits.route_size (choose_valid good.size good.positive) u.ready.path
  have env := pack_size (le_refl (graph node G).length) c route
  have src := pair_size (radius_size u.ready path.fraction) (parent_size good full budget path)
  exact pack_size env src (EventBits.journal_size good)
end

/-! An empty job has zero payload even at positive fuel. Only a nonterminal job requires a size estimate for a descriptor. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b : ℕ) (L : EventLog V)

def size :=
  let g := (graph node G).length
  descLimit (chooseScale G.verts.card b) (Fintype.card V) g (Units.endDigits G g) L.length

variable {G b L} {k : ℕ} {x : RootPoint V}
    (good : Compute.Good G b k L) (full : G.verts = Finset.univ) (budget : k ≤ Units.hi G)
    (query : Compute.query G b k L = some x)

include good full budget query

theorem job_size (j : Job V) (reach : Compute.Reach G b k L x j.path j.need)
    {N : ℕ} (depth : j.n ≤ N) :
    (job G b k L x j).length ≤ pairLimit (Nat.size N) (size G b L) := by
  rcases j with ⟨n,a,r⟩
  by_cases stop : n = 0 ∨ r.small
  · simp [job,stop]
  have large : ¬r.small := fun h => stop (.inr h)
  obtain ⟨u,path⟩ := Compute.trackAt G b k L x good query a r reach large
  have hn : n.bits.length ≤ Nat.size N := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size depth
  simp only [job,stop,ite_false,TaskBits.token_eq path]
  exact pair_size hn (desc_size good full budget path)
end

/-! The original call count pays for every pending slot, including skipped jobs. This estimate covers every intermediate stack on a failed or successful sweep. -/

section
theorem list_size {I : Type} (f : I → Word) (xs : List I) {n b : ℕ} (count : xs.length ≤ n)
    (each : ∀ i ∈ xs, (f i).length ≤ b) : (listKey f xs).length ≤ bagBound n b := by
  have h := UnitBox.fields_length (L := b) (xs.map f) (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact each i hi)
  rw [Fund.Packed.fields_eq,List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ count)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}

theorem pending_size (good : Compute.Good G b k L) (full : G.verts = Finset.univ)
    (budget : k ≤ Units.hi G) (query : Compute.query G b k L = some x) (i : ℕ) :
    let r := Store.root G b k x
    let P := Machine.plan G b k
    let read := Lookup.read (Lookup.pick G b k) L x
    let s := (step P read)^[i] (start r)
    (listKey (job G b k L x) (pending s)).length ≤
      bagBound (Reader.calls P read r.k [] r - i) (pairLimit (Nat.size r.k) (size G b L)) := by
  let r := Store.root G b k x
  have h := Front.sweep_prefix (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x) r i
  refine list_size _ _ h.2 ?_
  intro j hj
  obtain ⟨reach,depth⟩ := h.1 j hj
  exact job_size good full budget query j reach ((Nat.le_add_left ..).trans_eq depth)
end

end Polylog.Exact.ExtentBits
