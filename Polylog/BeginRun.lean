import Polylog.SeedRun
import Polylog.SweepRun

/-! The empty route uses the initial frame. Its level zero quota is exactly the initial depth. -/

namespace Polylog.Exact.BeginBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open Fund.Packed (capture bufferWord)
open SeedBits (input)
open VisitBits (desc)
attribute [local irreducible] Model.run rootAnswer Lookup.pick

section
noncomputable def fuel (b : ℕ) (g : Word) :=
  let cfg := RouteBits.fromGraph b g
  ActiveBits.amount cfg (RouteBits.start cfg) (Nat.bits 0)

noncomputable def fuel_machine (b : ℕ) : PolyComputes (fuel b) :=
  let cfg := RouteBits.fromGraph_machine b
  ActiveBits.amount_machine cfg (after cfg RouteBits.start_machine) (const_computes (Nat.bits 0))

noncomputable def descriptor (w buf : Word) :=
  let g := items w
  let price := ratio (pairBits (ScaleInput.den g,context w))
  pack (pack g price []) (pairBits (BinaryRational.encode (1/2),buf)) (accum w)

noncomputable def descriptor_machine {f : Word → Word} (buf : PolyComputes f) :
    PolyComputes (fun w => descriptor w (f w)) :=
  let d := after items_computes ScaleInput.den_machine
  let price := after (d.pair context_computes) ratio_machine
  let env := pack_computes items_computes price (const_computes [])
  pack_computes env ((const_computes (BinaryRational.encode (1/2))).pair buf) accum_computes

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} (h : EventLog.Running G b k L x)

include h

theorem fuel_eq : fuel b (graph node G) = (Store.root G b k x).k.bits := by
  have v := Frame.first_valid (choose_valid h.size h.positive)
  dsimp only [fuel]
  rw [RouteBits.fromGraph_eq G b h.positive,RouteBits.start_eq,
    ActiveBits.amount_eq v (Nat.zero_le _),v.zero]
  rfl

theorem descriptor_eq :
    descriptor (input G k L) (bufferWord (capture (Origin.sheet G b k L.seed).tape)) =
      desc L h.visit := by
  dsimp only [descriptor]
  rw [input,items_pack,context_pack,accum_pack,ScaleInput.den_eq,ratio_eq]
  rfl
end

/-! A small request still occupies one stack entry. The entry may be empty. -/

section
def single (skip : Bool) (n src : Word) :=
  true :: WordList.cons (if skip then [] else pairBits (n,src)) []

noncomputable def initWord (b : ℕ) (w buf : Word) :=
  let g := items w
  let skip := TinyBits.inspect (vertices g) buf (BinaryRational.encode (1/2))
  single skip (fuel b g) (descriptor w buf)

noncomputable def initWord_machine (b : ℕ) {f : Word → Word} (buf : PolyComputes f) :
    PolyComputes (fun w => initWord b w (f w)) :=
  let xs := after items_computes vertices_machine
  let skip := TinyBits.inspect_machine xs buf (const_computes (BinaryRational.encode (1/2)))
  let active := (after items_computes (fuel_machine b)).pair (descriptor_machine buf)
  let job := skip.cond (const_computes []) active
  Compile.prepend true (WordList.cons_computes job (const_computes []))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} (h : EventLog.Running G b k L x)

include h in
theorem initWord_eq (full : G.verts = Finset.univ) :
    initWord b (input G k L) (bufferWord (capture (Origin.sheet G b k L.seed).tape)) =
      SweepBits.init G b k L x := by
  let r := Store.root G b k x
  let t := (Origin.sheet G b k L.seed).tape
  have test := TinyBits.inspect_eq r t h.live.ready.last h.live.ready.point
  rw [show r.τ = 1/2 by rfl] at test
  have g : items (input G k L) = graph node G := items_pack _ _ _
  have nz : r.k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
  dsimp only [initWord]
  rw [g,vertices_eq,full,test,fuel_eq h,descriptor_eq h]
  change single (decide r.small) r.k.bits (desc L h.visit) =
    true :: WordList.cons (TaskBits.job G b k L x ⟨r.k,[],r⟩) []
  have tok : TaskBits.token G b k L x [] r = desc L h.visit := TaskBits.token_eq (Track.root h)
  simp only [single,TaskBits.job,nz,false_or,decide_eq_true_eq,tok]
end

/-! An infeasible root returns the empty word. Every successful query starts with a live stack flag. -/

section
noncomputable def launch (b : ℕ) (seed : Word → Word) (w : Word) :=
  if (seed w).head?.getD false then initWord b w (seed w).tail else []

noncomputable def launch_machine (b : ℕ) {seed : Word → Word} (m : PolyComputes seed) :
    PolyComputes (launch b seed) :=
  (after m head_computes).cond (initWord_machine b (after m WordOperations.tail_computes))
    (const_computes [])

theorem uniform_begin (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V}, G.verts = Finset.univ → Compute.Good G b k L →
      run (input G k L) = ((Compute.query G b k L).map (SweepBits.init G b k L)).getD [] := by
  obtain ⟨seed,⟨m⟩,ok⟩ := SeedBits.uniform_seed b hb
  refine ⟨launch b seed,⟨launch_machine b m⟩,?_⟩
  intro V ord ft G rel k L full good
  rw [launch,ok G k L full]
  cases query : Compute.query G b k L with
  | none => rfl
  | some x =>
    obtain ⟨_,_,mem⟩ := good.memory
    have h : EventLog.Running G b k L x :=
      ⟨good.size,hb,Lookup.root G b k _ mem.2.2,query⟩
    exact initWord_eq h full
end

end Polylog.Exact.BeginBits
