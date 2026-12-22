import Polylog.ActiveRun
import Polylog.BindRun

/-! A visit supplies one descriptor for every level. The graph bounds the unary exponent. A single binary power gives the denominator. -/

namespace Polylog.Exact.VisitBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open ActiveBits (amount amount_machine)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
noncomputable def width (cfg radius j : Word) :=
  let e := true :: Fill.run Fill.reach j (items cfg)
  let d := NaturalArray.exponentiate (pairBits (e,Nat.bits (2^24)))
  EpochBits.ratio radius (BinaryRational.natWords d)

noncomputable def width_machine {a b d : Word → Word}
    (cfg : PolyComputes a) (radius : PolyComputes b) (j : PolyComputes d) :
    PolyComputes (fun x => width (a x) (b x) (d x)) :=
  let e := Compile.prepend true (Fill.run_machine Fill.reach_machine j (after cfg items_computes))
  let p := after (e.pair (const_computes (Nat.bits (2^24)))) NaturalArray.exponentiate_computes
  EpochBits.ratio_machine radius (after p BinaryRational.natWords_computes)

theorem width_eq {V : Type} (r : Request V) {A : Scale} {j : ℕ} (hj : j ≤ A.L) :
    width (RouteBits.config A) (BinaryRational.encode r.τ) j.bits =
      BinaryRational.encode (Sheet.widthAt r j) := by
  have le : j ≤ (List.replicate A.L true).length := by simpa using hj
  rw [width,RouteBits.config,items_pack,Fill.reach_eq _ _ le]
  dsimp only
  rw [NaturalArray.exponentiate_pair,
    List.length_cons,List.length_replicate,BinaryRational.natWords_bits,EpochBits.ratio_eq,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Sheet.widthAt,Schedule.rho,Plan.C]

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

def desc (L : EventLog V) (u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r) :=
  pack (pack (graph node G) (BinaryRational.encode (k / Units.den G)) (EventBits.route u.data.route))
    (pairBits (BinaryRational.encode r.τ,bufferWord (capture u.data.tape))) (EventBits.journal node L)
end

/-! Recover the level parameters from a single route. Use the same reconstructed frame for both capacity lookups. -/

section
noncomputable def form (env cfg f slots radius buf log j : Word) :=
  let nextQuota := amount cfg f (ScaleInput.add j (Nat.bits 1))
  let raw := pack nextQuota (width cfg radius j) (UnaryResources.lengthBits (items cfg))
  let src := pack raw (UnaryResources.lengthBits (items slots)) buf
  pack (pack (items env) (context env) (pairBits (accum env,j))) src (pairBits (log,amount cfg f j))

noncomputable def form_machine {a b c d e g h i : Word → Word}
    (env : PolyComputes a) (cfg : PolyComputes b) (f : PolyComputes c) (slots : PolyComputes d)
    (radius : PolyComputes e) (buf : PolyComputes g) (log : PolyComputes h) (j : PolyComputes i) :
    PolyComputes (fun x => form (a x) (b x) (c x) (d x) (e x) (g x) (h x) (i x)) :=
  let nextQuota := amount_machine cfg f (NatOps.add j (const_computes (Nat.bits 1)))
  let size := UnaryResources.lengthBits_computes
  let raw := pack_computes nextQuota (width_machine cfg radius j) (after (after cfg items_computes) size)
  let src := pack_computes raw (after (after slots items_computes) size) buf
  let args := pack_computes (after env items_computes) (after env context_computes)
    ((after env accum_computes).pair j)
  pack_computes args src (log.pair (amount_machine cfg f j))

noncomputable def query (b : ℕ) (desc j : Word) :=
  let env := items desc
  let cfg := RouteBits.fromGraph b (items env)
  form env cfg (RouteBits.restore cfg (accum env)) (SlotBits.fromGraph b (items env))
    (extractPrefix (context desc)) (discardPrefix (context desc)) (accum desc) j

noncomputable def query_machine (b : ℕ) (hb : 0 < b) {a d : Word → Word}
    (desc : PolyComputes a) (j : PolyComputes d) :
    PolyComputes (fun x => query b (a x) (d x)) :=
  let env := after desc items_computes
  let g := after env items_computes
  let cfg := after g (RouteBits.fromGraph_machine b)
  let z := after desc context_computes
  form_machine env cfg (RouteBits.restore_machine cfg (after env accum_computes))
    (after g (SlotBits.fromGraph_machine b hb)) (first z) (second z) (after desc accum_computes) j
end

/-! The same level word is used for preparation and for the selected child. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local irreducible] form RouteBits.restore in
theorem query_eq (hb : 0 < b) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    query b (desc L u) j.bits = QueryBits.input L u j := by
  let A := chooseScale G.verts.card b
  let F := u.data.frame A
  have v : F.Valid A := u.ready.align.params
  have depth : F.m = r.m := u.ready.align.rem
  have hj : j ≤ F.m := by rw [depth]; exact live.1
  have pair := ActiveBits.quota_pair v hj
  have bound : j ≤ A.L := (hj.trans v.depth).trans v.params.depth
  simp only [query,desc,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,RouteBits.fromGraph_eq G b hb,SlotBits.fromGraph_eq]
  rw [RouteBits.restore_eq v.params u.ready.path]
  change form _ (RouteBits.config A) (RouteBits.code F) (SlotBits.bundle A) _ _ _ _ = _
  rw [form,(Prod.mk.inj pair).1,(Prod.mk.inj pair).2,width_eq r bound]
  simp only [QueryBits.input,SupplyBits.config,TrackBits.rawParams,items_pack,context_pack,
    accum_pack,SlotBits.bundle,RouteBits.config,UnaryResources.lengthBits_eq,List.length_replicate]
  rfl

def level (t : Word) :=
  if t.head?.getD false then extractPrefix t.tail else t.tail

noncomputable def level_machine : PolyComputes level :=
  head_computes.cond (first WordOperations.tail_computes) WordOperations.tail_computes

theorem level_eq (t : Ticket V) :
    level (EmitBits.code t) = (Page.level t).bits := by
  cases t with
  | old => rfl
  | window => exact extractPrefix_pairBits ..
end

/-! Concatenating the active level blocks gives precisely the ticket list of the prepared page, in traversal order. -/

section
noncomputable def block (b : ℕ) (w : Word) :=
  RouteBits.tickets b (query b (extractPrefix w) (discardPrefix w))

noncomputable def block_machine (b : ℕ) (hb : 0 < b) : PolyComputes (block b) :=
  let m := after (query_machine b hb extractPrefix_computes discardPrefix_computes)
    (RouteBits.tickets_machine b hb)
  m

noncomputable def page (b : ℕ) (w : Word) :=
  let env := items w
  collect (block b) w (ActiveBits.schedule b (items env) (accum env))

noncomputable def page_machine (b : ℕ) (hb : 0 < b) : PolyComputes (page b) :=
  let g := after items_computes items_computes
  let path := after items_computes accum_computes
  collect_machine (block_machine b hb) id_computes (ActiveBits.schedule_machine b g path)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem page_eq {L : EventLog V} {x : RootPoint V} {a : Address V} {M : Page V}
    (full : G.verts = Finset.univ) (valid : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok M) :
    page b (desc L u) = listKey EmitBits.code M.tickets := by
  let D := u.data.schedule (chooseScale G.verts.card b) r
  have levels : ActiveBits.schedule b (items (items (desc L u))) (accum (items (desc L u))) =
      listKey Nat.bits (D.levels r) := by
    simp only [desc,items_pack,accum_pack]
    exact ActiveBits.schedule_eq (u := u) valid.positive
  dsimp only [page]
  rw [levels,PageBits.prepared_list u.ready done]
  refine collect_eq (D.levels r) Nat.bits EmitBits.code M.ticketsAt ?_
  intro j hj
  have live : u.data.active (chooseScale G.verts.card b) r j := (D.mem_levels r j).mp hj
  rw [block,extractPrefix_pairBits,discardPrefix_pairBits,query_eq valid.positive L j live]
  exact RouteBits.tickets_eq full valid path done j live
end

/-! Selecting a ticket now requires only the descriptor and ticket. The input contains no level report or externally supplied quantities. -/

section
noncomputable def select (b : ℕ) (x : Word) :=
  let t := discardPrefix x
  pairBits (query b (extractPrefix x) (level t),t)

noncomputable def select_machine (b : ℕ) (hb : 0 < b) : PolyComputes (select b) :=
  (query_machine b hb extractPrefix_computes (after discardPrefix_computes level_machine)).pair
    discardPrefix_computes

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem select_eq (hb : 0 < b) (L : EventLog V) {t : Ticket V}
    (live : u.data.active (chooseScale G.verts.card b) r (Page.level t)) :
    select b (pairBits (desc L u,EmitBits.code t)) =
      pairBits (QueryBits.input L u (Page.level t),EmitBits.code t) := by
  dsimp only [select]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,level_eq,query_eq hb L _ live]

theorem uniform_tape (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ {t : Ticket V} {s : Request V}
        {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}, u.Child L t s v →
        run (pairBits (desc L u,EmitBits.code t)) = bufferWord (capture v.data.tape) := by
  obtain ⟨run,⟨M⟩,ok⟩ := BindBits.uniform_child b hb
  refine ⟨fun x => run (select b x),⟨after (select_machine b hb) M⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path t s v edge
  have live : u.data.active (chooseScale G.verts.card b) r (Page.level t) := by
    cases edge with
    | old a => exact a
    | window a => exact a
  dsimp only
  rw [select_eq hb L live]
  exact ok full valid path edge
end

end Polylog.Exact.VisitBits
