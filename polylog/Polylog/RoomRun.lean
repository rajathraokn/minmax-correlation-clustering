import Polylog.BeginRun

/-! All three counters are priced against the original graph length. Use the retry invariant to control the journal length before constructing the sweep. No extra padding travels with an instance. -/

namespace Polylog.Exact.RoomBits
open Compile Work Fund Shared.LP Compute.Good
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open ScaleInput (node bagBound)
open SizeBits (packLimit pairLimit tapeLimit)
open Fund.Packed (bufferLimit entryLimit arrayLimit)
open EventBits (journalLimit payloadLimit ownerLimit routeLimit fieldBound)

section
structure Layout (b : ℕ) where
  n : ℕ
  g : ℕ
  m : ℕ
  pos : 0 < n
  read : n ≤ g
  log : m ≤ (chooseScale n b).fuel

variable {b : ℕ}

def params (d : Layout b) := chooseScale d.n b
def bits (d : Layout b) := d.n + (d.g + d.n^2*(d.g+d.g) + 1)
def clock (d : Layout b) := Front.limit (params d) d.n
def extent (d : Layout b) := ExtentBits.descLimit (params d) d.n d.g (bits d) d.m
def space (d : Layout b) :=
  bagBound (clock d) (pairLimit (Nat.size (Frame.first (params d)).k) (extent d)) + 1

def Fits (f : Layout b → ℕ) := ∃ p : Polynomial ℕ, ∀ d, f d ≤ p.eval d.g

theorem Fits.smaller {f g : Layout b → ℕ} (h : Fits f) (le : ∀ i, g i ≤ f i) : Fits g := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun i => (le i).trans (hp i)⟩

theorem Fits.graph : Fits (b := b) Layout.g :=
  ⟨Polynomial.X,fun i => (Polynomial.eval_X (x := i.g)).symm.le⟩

theorem Fits.vertices : Fits (b := b) Layout.n :=
  Fits.graph.smaller Layout.read
end

/-! Compose polynomials without expanding them. Only split a sum, a product or a fixed power. The tactic deliberately leaves shrinking to separate inequalities. -/

section
variable {b : ℕ} {f g : Layout b → ℕ}

theorem Fits.constant (c : ℕ) : Fits (b := b) (fun _ => c) :=
  ⟨Polynomial.C c,fun d => by rw [Polynomial.eval_C]⟩

theorem Fits.add (u : Fits f) (v : Fits g) : Fits (fun d => f d + g d) := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨p+q,fun d => ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (hp d) (hq d)

theorem Fits.mul (u : Fits f) (v : Fits g) : Fits (fun d => f d * g d) := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨p*q,fun d => ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (hp d) (hq d)

theorem Fits.pow (u : Fits f) (k : ℕ) : Fits (fun d => f d ^ k) := by
  obtain ⟨p,hp⟩ := u
  refine ⟨p^k,fun d => ?_⟩
  rw [Polynomial.eval_pow]
  exact Nat.pow_le_pow_left (hp d) k

scoped macro "close_layout" : tactic => `(tactic| ((with_reducible repeat' first
  | exact Fits.constant _ | exact Fits.graph | exact Fits.vertices | assumption
  | apply Fits.add | apply Fits.mul | apply Fits.pow); done))
end

/-! The previous retry bound already prices every journal. At fixed accuracy, the two nonconstant powers needed for a sweep are covered by the initial frame and slot estimates. -/

section
variable {b : ℕ}

theorem Fits.level : Fits (fun d : Layout b => (params d).L) := by
  refine ((Fits.constant 2).mul Fits.vertices).smaller (fun d => ?_)
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem Fits.initial : Fits (fun d : Layout b => (Frame.first (params d)).k) := by
  refine ((Fits.constant 2).mul Fits.vertices).smaller (fun d => ?_)
  exact (Frame.first_size (A := params d) d.pos rfl).2.le

theorem Fits.precision : Fits (b := b) bits := by
  unfold bits
  close_layout

theorem Fits.exponent : Fits (fun d : Layout b => (params d).ν) := Fits.constant (2^b)

variable (hb : 0 < b)
include hb

theorem Fits.retries : Fits (fun d : Layout b => (params d).fuel) := by
  refine (((Fits.constant 16).mul (Fits.vertices.pow 2)).pow (28*(2^b+150)+5)).smaller
    (fun d => ?_)
  exact Work.sweep_bound d.pos hb

theorem Fits.records : Fits (b := b) Layout.m :=
  (Fits.retries hb).smaller Layout.log

theorem Fits.mesh : Fits (fun d : Layout b => (params d).meshSize) :=
  ⟨Fill.cap b,fun d => (Fill.mesh_cap b hb d.n).trans (polynomial_monotone _ d.read)⟩

theorem Fits.sweep : Fits (b := b) clock := by
  have P : Fits (fun d : Layout b => (params d).P) :=
    ⟨SlotBits.envelope,fun d => (SlotBits.limit b hb d.n).trans (polynomial_monotone _ d.read)⟩
  have H : Fits (fun d : Layout b => (params d).H) :=
    ((Fits.constant 2).mul Fits.level).smaller (fun d => (choose_valid d.pos hb).pad.2)
  have size : Fits (fun d : Layout b => (params d).rootSize) :=
    Fits.initial.mul Fits.initial
  have R := size.pow (20*(2^b+150)+2)
  exact (Fits.constant 1).add (((Fits.constant 2).mul R).mul
    (H.mul ((Fits.constant 1).add ((Fits.vertices.pow 2).mul P))))
end

/-! Share the determinant estimate for both kinds of linear programs. Each output is priced from its own original coefficients. -/

section
variable {b : ℕ} {r a e : Layout b → ℕ}

theorem Fits.answer (rows : Fits r) (axes : Fits a) (height : Fits e) :
    Fits (fun d => Model.resultBits (r d) (r d*(allowanceRows d.n + 2*a d))
      (Model.denseDigits d.n (a d) (matrixDigits (rowDigits d.n (e d))
        ((params d).L*((params d).ν+157))))) := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  have cols : Fits (fun d => r d*(allowanceRows d.n + 2*a d)) := by
    unfold allowanceRows
    close_layout
  have h : Fits (fun d => Model.denseDigits d.n (a d)
      (matrixDigits (rowDigits d.n (e d)) ((params d).L*((params d).ν+157)))) := by
    unfold Model.denseDigits allowanceRows matrixDigits rowDigits meanDigits
    close_layout
  unfold Model.resultBits Gram.detBits Clear.digits
  close_layout

variable (hb : 0 < b)
include hb

theorem Fits.outputs : Fits (fun d : Layout b => outputBits (params d) d.n (bits d)) := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  have e := Fits.precision (b := b)
  have f := Fits.retries hb
  have m := Fits.mesh hb
  have forest : Fits (fun d : Layout b => forestLimit d.n (params d).fuel) := by
    unfold forestLimit
    close_layout
  have root : Fits (fun d : Layout b => rootBits (params d) d.n (bits d)) := by
    unfold rootBits
    apply Fits.answer _ _ e
    · unfold mainRows rowsFor unitRows
      close_layout
    · close_layout
  have joint : Fits (fun d : Layout b => levelBits (params d) d.n (bits d)) := by
    unfold levelBits
    apply Fits.answer
    · unfold jointRows rowsFor unitRows
      close_layout
    · close_layout
    · unfold Sheet.jointDigits
      close_layout
  exact root.add joint

theorem Fits.tape : Fits (fun d : Layout b => tapeLimit (params d) d.n (bits d) d.m) := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  have m := Fits.records hb
  have out := Fits.outputs hb
  have tape : Fits (fun d : Layout b => tapeBits (params d) d.n (bits d)) := by
    unfold tapeBits clockBits errorBits axesBound
    close_layout
  unfold tapeLimit bufferLimit entryLimit arrayLimit
  close_layout
end

/-! Journal payloads and descriptors have a common bound for every generated history, including every skipped job. -/

section
variable {b : ℕ} (hb : 0 < b)

theorem Fits.route : Fits (fun d : Layout b => routeLimit (params d)) := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  unfold routeLimit fieldBound bagBound
  close_layout

include hb

theorem Fits.journal : Fits (fun d : Layout b => journalLimit (params d) d.n d.m) := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  have m := Fits.records hb
  have r := Fits.route (b := b)
  have owner : Fits (fun d : Layout b => ownerLimit (params d)) := by
    unfold ownerLimit fieldBound
    close_layout
  unfold journalLimit payloadLimit FlatNet.storage FlatNet.limit bagBound
  close_layout

theorem Fits.descriptor : Fits (b := b) extent := by
  have l := Fits.level (b := b)
  have v := Fits.exponent (b := b)
  have e := Fits.precision (b := b)
  have r := Fits.route (b := b)
  have t := Fits.tape hb
  have j := Fits.journal hb
  unfold extent ExtentBits.descLimit packLimit pairLimit Dense.fieldBits
  close_layout

theorem Fits.stack : Fits (b := b) space := by
  have c := Fits.sweep hb
  have s := Fits.descriptor hb
  have n : Fits (fun d : Layout b => Nat.size (Frame.first (params d)).k) :=
    Fits.initial.smaller (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)
  unfold space bagBound pairLimit
  close_layout
end

/-! A single polynomial chosen before the graph suffices for both sweep counters, every later retry and the complete encoded journal. -/

section
theorem polynomial (b : ℕ) (hb : 0 < b) :
    ∃ p : Polynomial ℕ,
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V}, G.verts = Finset.univ → Compute.Good G b k L →
        let N := p.eval (graph node G).length
        SweepBits.clockLimit G b ≤ N ∧ SweepBits.slotLimit G b L ≤ N ∧
        (chooseScale G.verts.card b).fuel ≤ N ∧ (EventBits.journal node L).length ≤ N := by
  obtain ⟨p,hp⟩ := (((Fits.sweep hb).add (Fits.stack hb)).add
    (Fits.retries hb)).add (Fits.journal hb)
  refine ⟨p,?_⟩
  intro V ord ft G rel k L full good
  let d : Layout b :=
    ⟨G.verts.card,(graph node G).length,L.length,good.size,LevelBits.graph_vertices node G,
      good.length_lt.le⟩
  have n : Fintype.card V = G.verts.card := by rw [full,Finset.card_univ]
  have sum : SweepBits.clockLimit G b + SweepBits.slotLimit G b L +
      (chooseScale G.verts.card b).fuel +
      journalLimit (chooseScale G.verts.card b) (Fintype.card V) L.length ≤
      p.eval (graph node G).length := by
    unfold SweepBits.slotLimit SweepBits.clockLimit ExtentBits.size
    rw [n]
    exact hp d
  have le := EventBits.journal_size good
  dsimp only
  omega
end

end Polylog.Exact.RoomBits
