import Polylog.FeeChild

/-! A single pass over all vertex codes produces the exact bit mask. Any enumeration with the right membership works, including an overlapping concatenation. -/

namespace Polylog.Exact.OldBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Work Fund
open ScaleInput (node node_injective)
open Fund.Packed (mask entryWord bufferWord capture)
open TrackBits (frame zip_same slice slice_machine slice_eq)
open SupplyBits (rowsOf row_eq)
open JointBits (metric)

section
noncomputable def bit (x : Word) :=
  [!(Agree.absent (pairBits (discardPrefix x,extractPrefix x)))]

noncomputable def bit_machine : PolyComputes bit :=
  FeeBits.not_machine (after (discardPrefix_computes.pair extractPrefix_computes) Agree.absent_machine)

noncomputable def toMask (xs y : Word) := collect bit y xs

noncomputable def toMask_machine {a b : Word → Word} (xs : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun x => toMask (a x) (b x)) :=
  collect_machine bit_machine y xs

theorem packed_bits (s : List Bool) (a : Word) :
    (s.map (fun b => [b])).foldl (operation Join.snoc []) a = a ++ s := by
  induction s generalizing a with
  | nil => exact (List.append_nil _).symm
  | cons b s ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    change Join.snoc (pack [] [b] a) ++ _ = _
    rw [Join.snoc,context_pack,accum_pack,List.append_assoc]
    rfl

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
include hc

theorem toMask_list (l : List V) (s : Finset V) (eq : ∀ v, v ∈ l ↔ v ∈ s) :
    toMask (setKey c Finset.univ) (listKey c l) = mask s := by
  have rep : walk bit (listKey c l) (setKey c Finset.univ) =
      WordList.encode ((mask s).map fun b => [b]) := by
    rw [mask,List.map_map]
    refine walk_eq (Finset.univ.sort (· ≤ ·)) c (fun v => [decide (v ∈ s)]) ?_
    intro v _
    simp [bit,discardPrefix_pairBits,extractPrefix_pairBits,FeeBits.absent_set c hc,eq v]
  rw [toMask,collect,rep,ShortFold.eq Join.short,packed_bits,List.nil_append]

theorem toMask_eq (s : Finset V) :
    toMask (setKey c Finset.univ) (setKey c s) = mask s := by
  unfold setKey
  exact toMask_list c hc (s.sort (· ≤ ·)) s (by simp)

theorem toMask_union (a b : Finset V) :
    toMask (setKey c Finset.univ) (setKey c a ++ setKey c b) = mask (a ∪ b) := by
  have eq : setKey c a ++ setKey c b = listKey c (a.sort ++ b.sort) := by
    rw [setKey,setKey,listKey,listKey,listKey,List.map_append,WordList.encode_append]
  rw [eq]
  exact toMask_list c hc _ _ (by simp)
end

/-! Zip the new domain lists with the old rows. Only the leading field changes. The clock and complete distance matrix are copied together. -/

section
noncomputable def replace (x : Word) :=
  let v := discardPrefix x
  pairBits (toMask (extractPrefix x) (extractPrefix v),discardPrefix (discardPrefix v))

noncomputable def replace_machine : PolyComputes replace :=
  let v := discardPrefix_computes
  (toMask_machine extractPrefix_computes (first v)).pair (second (second v))

noncomputable def remask (xs ys rs : Word) :=
  walk replace xs (WordList.Zip.run (pairBits (ys,rs)))

noncomputable def remask_machine {a b d : Word → Word}
    (xs : PolyComputes a) (ys : PolyComputes b) (rs : PolyComputes d) :
    PolyComputes (fun x => remask (a x) (b x) (d x)) :=
  walk_machine replace_machine xs (after (ys.pair rs) WordList.Zip.run_computes)

variable {V : Type} [LinearOrder V] [Fintype V] (t : Tape V) (Z : ℕ → Finset V)

theorem remask_eq (a n : ℕ) :
    remask (setKey node (Finset.univ : Finset V))
      (listKey (fun i => setKey node (Z i)) (List.range (n+1)))
      (listKey (fun i => entryWord (frame t (a+i))) (List.range (n+1))) =
      rowsOf (Tape.restrict Z t (a+·) n) := by
  rw [remask,zip_same]
  refine walk_eq (List.range (n+1))
    (fun i => pairBits (setKey node (Z i),entryWord (frame t (a+i))))
    (fun i => entryWord (frame (Tape.restrict Z t (a+·) n) i)) ?_
  intro i _
  simp only [replace,discardPrefix_pairBits,extractPrefix_pairBits,row_eq,
    toMask_eq node node_injective]
  rfl
end

/-! Store the exact suffix, including the final observation even when the offset is the last index. -/

section
noncomputable def rebind (xs ys src start err : Word) :=
  pairBits (err,remask xs ys (slice start src))

noncomputable def rebind_machine {a b d e f : Word → Word}
    (xs : PolyComputes a) (ys : PolyComputes b) (src : PolyComputes d)
    (start : PolyComputes e) (err : PolyComputes f) :
    PolyComputes (fun x => rebind (a x) (b x) (d x) (e x) (f x)) :=
  err.pair (remask_machine xs ys (slice_machine start src))

variable {V : Type} [LinearOrder V] [Fintype V] (t : Tape V)

theorem buffer_eq :
    bufferWord (capture t) = pairBits (BinaryRational.encode t.error,rowsOf t) := by
  change pairBits (Fund.Packed.rational t.error,
    UnitBox.fields ((Array.ofFn fun i : Fin (t.N+1) => frame t i.val).toList.map entryWord)) = _
  rw [Fund.Packed.rational_eq,Fund.Packed.fields_eq,JointBits.indexed t.N (frame t),List.map_map]
  rfl

theorem rebind_eq (Z : ℕ → Finset V) {a n : ℕ} (last : a+n = t.N) :
    rebind (setKey node (Finset.univ : Finset V))
      (listKey (fun i => setKey node (Z i)) (List.range (n+1)))
      (rowsOf t) a.bits (BinaryRational.encode t.error) =
      bufferWord (capture (Tape.restrict Z t (a+·) n)) := by
  have eq : t.N-a = n := by omega
  rw [rebind,rowsOf,slice_eq _ (show a ≤ t.N by omega),eq,remask_eq,buffer_eq]
  rfl
end

/-! The replacement has the same width on every row. The length of an old child tape is bounded by the parent tape length itself, independently of the depth. -/

section
theorem equal_size {I : Type} (l : List I) (f g : I → Word)
    (eq : ∀ i, (f i).length = (g i).length) :
    (listKey f l).length = (listKey g l).length := by
  unfold listKey
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,WordList.encode,WordList.encode,
      WordList.length_cons,WordList.length_cons,eq i,ih]

theorem suffix_size (f : ℕ → Word) {a n m : ℕ} (last : a+n = m) :
    (listKey (fun i => f (a+i)) (List.range (n+1))).length ≤
      (listKey f (List.range (m+1))).length := by
  rw [← last,Nat.add_assoc,List.range_add (n := a) (m := n+1),listKey,listKey,
    List.map_append,List.map_map,WordList.length_encode_append]
  exact Nat.le_add_left _ _

variable {V : Type} [LinearOrder V] [Fintype V] (t : Tape V) (Z : ℕ → Finset V)

theorem suffix_exact (a n : ℕ) :
    (rowsOf (Tape.restrict Z t (a+·) n)).length =
      (listKey (fun i => entryWord (frame t (a+i))) (List.range (n+1))).length := by
  apply equal_size (List.range (n+1)) (fun i => entryWord (frame (Tape.restrict Z t (a+·) n) i))
  intro i
  simp only [row_eq,pairBits_length,mask,List.length_map]
  rfl

theorem restrict_size {a n : ℕ} (last : a+n = t.N) :
    (bufferWord (capture (Tape.restrict Z t (a+·) n))).length ≤ (bufferWord (capture t)).length := by
  rw [buffer_eq,buffer_eq,pairBits_length,pairBits_length,suffix_exact]
  exact Nat.add_le_add_left (suffix_size (fun i => entryWord (frame t i)) last) _

theorem epoch_size (b : ℕ) (z : ℚ) (L : ℕ) :
    (bufferWord (capture (t.epoch b z L))).length ≤ (bufferWord (capture t)).length := by
  rw [buffer_eq,buffer_eq,pairBits_length,pairBits_length]
  exact Nat.add_le_add_left (suffix_size (fun i => entryWord (frame t i)) (t.endTime b z L)) _
end

/-! The supplier view and the saved level agree on the time translation. Two successive restrictions give a depth-independent size bound. -/

section
open Fund.Sheet
open SupplyBits (view config)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def fromView (xs raw src data err : Word) :=
  let args := FeeBits.prepare xs raw src data
  let ys := FeeBits.child args data
  rebind xs ys (accum src) (items (extractPrefix data)) err

noncomputable def fromView_machine {a b d e f : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b) (src : PolyComputes d)
    (data : PolyComputes e) (err : PolyComputes f) :
    PolyComputes (fun x => fromView (a x) (b x) (d x) (e x) (f x)) :=
  let args := FeeBits.prepare_machine xs raw src data
  let ys := FeeBits.child_machine args data
  rebind_machine xs ys (after src accum_computes) (after (first data) items_computes) err

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} [DecidableRel P.G.hard] (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j)

theorem fromView_eq (full : P.G.verts = Finset.univ) :
    fromView (setKey node (Finset.univ : Finset V)) (config D A r j)
      (view D A r j) (FeeBits.report h a) (BinaryRational.encode D.tape.error) =
        bufferWord (capture (oldTape h a)) := by
  have off : items (extractPrefix (FeeBits.report h a)) =
      ((D.raw A r j).offset (base h j) (h.scene j a) A.L).bits := by
    simp only [FeeBits.report,LevelBits.saved,extractPrefix_pairBits,items_pack]
  dsimp only [fromView]
  rw [FeeBits.child_eq h a full,off,SupplyBits.view,accum_pack]
  exact rebind_eq (D.view A r j) (oldSets h a)
    (a := (D.raw A r j).offset (base h j) (h.scene j a) A.L)
    (n := finish h (j := j)) (shift_end h a)

omit [DecidableRel P.G.hard] in
theorem child_size :
    (bufferWord (capture (oldTape h a))).length ≤ (bufferWord (capture D.tape)).length := by
  have m := restrict_size (D.view A r j) (oldSets h a)
    (a := (D.raw A r j).offset (base h j) (h.scene j a) A.L)
    (n := finish h (j := j)) (shift_end h a)
  exact m.trans (epoch_size D.tape ((D.frame A).b A j) (widthAt r j) A.L)
end

/-! One polynomial machine computes the complete serialized old tape for every active level of a reached visit. Neither the child domains nor the query list are supplied. -/

section
open Fund.Sheet
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def materialize (arg data : Word) :=
  let xs := vertices (items (items arg))
  let raw := items (context arg)
  let buf := accum (context arg)
  fromView xs raw (SupplyBits.scan xs raw buf) data (extractPrefix buf)

noncomputable def materialize_machine {a b : Word → Word}
    (arg : PolyComputes a) (data : PolyComputes b) :
    PolyComputes (fun x => materialize (a x) (b x)) :=
  let xs := after (after (after arg items_computes) items_computes) vertices_machine
  let src := after arg context_computes
  let raw := after src items_computes
  let buf := after src accum_computes
  fromView_machine xs raw (SupplyBits.scan_machine xs raw buf) data (first buf)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

local instance planHard (G : Graph V) [d : DecidableRel G.hard] (b k : ℕ) :
    DecidableRel (Machine.plan G b k).G.hard := d

theorem materialize_eq (full : G.verts = Finset.univ) (L : EventLog V) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    materialize (QueryBits.input L u j) (FeeBits.report u.ready live) =
      bufferWord (capture (oldTape u.ready live)) := by
  have verts := (vertices_eq node G).trans (congrArg (setKey node) full)
  have err : extractPrefix (bufferWord (capture u.data.tape)) =
      BinaryRational.encode u.data.tape.error := by
    rw [buffer_eq,extractPrefix_pairBits]
  simp only [materialize,QueryBits.input,items_pack,context_pack,accum_pack,verts,
    SupplyBits.scan_eq,err]
  exact fromView_eq u.ready live full

theorem uniform_old (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      run (QueryBits.input L u j) = bufferWord (capture (oldTape u.ready live)) := by
  obtain ⟨run,⟨M⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨fun x => materialize x (run x),⟨materialize_machine id_computes M⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live
  dsimp only
  rw [ok full valid path j live]
  exact materialize_eq full L j live
end

end Polylog.Exact.OldBits
