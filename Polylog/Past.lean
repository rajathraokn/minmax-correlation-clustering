import Polylog.Reload

/-! Any past observation is itself made on a generated log. An arbitrary
number of intervening sweeps can be discarded in one operation. -/
namespace Polylog.Fund.EventLog
open Work Shared
variable {V : Type} (L : EventLog V)

def past (i : ℕ) : EventLog V := L.drop (L.length-i)

theorem past_length {i : ℕ} (hi : i ≤ L.length) : (L.past i).length = i := by
  rw [past,List.length_drop]
  omega

theorem past_min (i j : ℕ) : (L.past j).past i = L.past (min j i) := by
  unfold past
  rw [List.length_drop,List.drop_drop]
  congr 1
  omega

theorem past_twice {i j : ℕ} (le : i ≤ j) :
    (L.past j).past i = L.past i := by
  rw [past_min,min_eq_right le]

theorem past_read {i j : ℕ} (le : i ≤ j) (key : Owner) :
    (L.past j).read i key = L.read i key :=
  congrArg (latest key) (L.past_twice le)

theorem past_save (key : Owner) (T : Net V) {i : ℕ} (hi : i ≤ L.length) :
    (L.save key T).past i = L.past i := by
  unfold past save
  rw [List.length_cons,show L.length+1-i=L.length-i+1 by omega,List.drop_succ_cons]

end Polylog.Fund.EventLog

namespace Polylog.Fund.Lookup
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)}
    {J : Shelf V} {L : EventLog V} (h : Generated G b k d J L)
include h

theorem Generated.past {i : ℕ} (hi : i ≤ L.length) :
    ∃ I, Generated G b k d I (L.past i) := by
  induction h with
  | start =>
    simp only [EventLog.past,List.drop_nil]
    exact ⟨_,.start⟩
  | @next J L x a r u j prev req hit v loc fail step ih =>
    change i ≤ L.length+1 at hi
    rcases hi.eq_or_lt with e|lt
    · have eq : i = (L.save u.owner (u.patch j)).length := e
      rw [eq,EventLog.past,Nat.sub_self,List.drop_zero]
      exact ⟨_,.next prev req hit v loc fail step⟩
    · have le : i ≤ L.length := Nat.le_of_lt_succ lt
      rw [EventLog.past_save _ _ _ le]
      exact ih le

/- A write on the actual prefix, retaining the witness to its domain. -/
omit h in
def Writes (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k))
    (L : EventLog V) (i : ℕ) (key : Owner) (Y : Finset V) :=
  ∃ I x a r u j, Generated G b k d I (L.past i) ∧
    reached G b k d (L.past i) x a r ∧ d (L.past i) x a r = some u ∧
    u.Local I ∧ u.Located (L.past i) ∧ u.blocked j ∧
    u.owner = key ∧ u.domain = Y ∧
    L.past (i+1) = (L.past i).save key (u.patch j)

theorem Generated.transition (key : Owner) {i : ℕ} (hi : i < L.length) :
    L.read (i+1) key = L.read i key ∨
    ∃ Y, Writes G b k d L i key Y ∧
      Net.Step G (k / den G) Y (L.read i key) Y (L.read (i+1) key) := by
  obtain ⟨I,gen⟩ := h.past (i := i+1) hi
  have n := L.past_length (i := i+1) hi
  have early := L.past_twice (Nat.le_succ i)
  generalize eq : L.past (i+1) = M at gen n early
  cases gen with
  | start => simp at n
  | @next K R x a r u j prev req hit v loc fail step =>
    change R.length+1 = i+1 at n
    have length := Nat.succ.inj n
    rw [EventLog.past_save _ _ _ length.ge,EventLog.past,length,Nat.sub_self,List.drop_zero] at early
    subst R
    change (L.past (i+1)).latest key = (L.past i).latest key ∨ _
    by_cases same : u.owner = key
    · subst key
      right
      refine ⟨u.domain,⟨K,x,a,r,u,j,prev,req,hit,v,loc,fail,rfl,rfl,eq⟩,?_⟩
      change Net.Step _ _ _ ((L.past i).latest u.owner) _ ((L.past (i+1)).latest u.owner)
      rw [eq,EventLog.stored,← loc.latest]
      exact step
    · left
      rw [eq,EventLog.unchanged _ _ _ same]

end Polylog.Fund.Lookup

/-! No path proof needs to be stored in a cache. It suffices to show
that writes of each key occur only within its lifetime and at the
correct domain. Other events require only growth of that domain. -/
namespace Polylog.Fund.Lookup
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)}
    {J : Shelf V} {L : EventLog V} (h : Generated G b k d J L)

def Aligned (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k))
    (L : EventLog V) (key : Owner) (s : ℕ) (D : ℕ → Finset V) :=
  ∀ i < L.length, ∀ Y, Writes G b k d L i key Y → s ≤ i ∧ Y = D (i-s)

variable {key : Owner} {s : ℕ} {D : ℕ → Finset V} (ok : Aligned G b k d L key s D)
include h ok

theorem Generated.fresh (time : s ≤ L.length) : L.read s key = .empty := by
  suffices ∀ i ≤ s, L.read i key = .empty from this s le_rfl
  intro i hi
  induction i with
  | zero => exact L.initial _
  | succ i ih =>
    rcases h.transition key (hi.trans time) with eq|⟨Y,w,_⟩
    · exact eq.trans (ih (Nat.le_of_succ_le hi))
    · have := (ok i (hi.trans time) Y w).1
      omega

theorem Generated.path {N : ℕ} (time : s+N ≤ L.length)
    (growth : ∀ i < N, D i ⊆ D (i+1)) :
    Net.Path G (k / den G) N D (fun i => L.read (s+i) key) := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_zero,h.fresh ok (by omega)]
    exact Built.start (G := G) (B := k / den G) _
  · intro i hi
    have le : s+i < L.length := by omega
    rcases h.transition key le with eq|⟨Y,w,step⟩
    · rw [← Nat.add_assoc,eq]
      exact Net.enlarge (growth _ hi)
    · have dom : Y = D i := by
        simpa using (ok _ le Y w).2
      subst Y
      rw [← Nat.add_assoc]
      exact step.trans (Net.enlarge (growth _ hi))

/-- A repair performed at time s+i can be compared directly to the
current supplier, even after any number of skipped visits. -/
theorem Generated.receipt {N i : ℕ} (time : s+N = L.length)
    (growth : ∀ t < N, D t ⊆ D (t+1)) (hi : i < N)
    {T : Net V} (write : L.past (s+i+1) = (L.past (s+i)).save key T) :
    Net.Step G (k / den G) (D i) T (D N) (L.latest key) := by
  have p := h.path ok time.le growth
  have jump := p.between (Nat.succ_le_of_lt hi) le_rfl
  have got : L.read (s+(i+1)) key = T := by
    rw [← Nat.add_assoc]
    change (L.past (s+i+1)).latest key = T
    rw [write,EventLog.stored]
  change Net.Step _ _ _ (L.read (s+(i+1)) key) _ (L.read (s+N) key) at jump
  rw [time,EventLog.last,got] at jump
  exact (Net.enlarge (growth _ hi)).trans jump

end Polylog.Fund.Lookup

namespace Polylog.Fund.Sheet
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V} {r : Request V}
    {D : Sheet V} (h : D.Ready A r P) (L : EventLog V) (j : ℕ)

def since := L.length - (D.raw A r j).N

theorem raw_read (time : D.tape.N ≤ L.length) (q : Pair h (j := j)) (i : ℕ) :
    ((reload h L).raw A r j).forest i q.val =
      L.read (since (D := D) (A := A) (r := r) L j + i) (queryKey h j q) := by
  let U := D.raw A r j
  have bound : U.N ≤ D.tape.N := Nat.sub_le ..
  change replay h L j (D.tape.N-U.N+i) q.val = L.read (L.length-U.N+i) _
  rw [replay,dite_eq_left q.property]
  have eq : L.length-D.tape.N+(D.tape.N-U.N+i) = L.length-U.N+i := by omega
  rw [eq]

variable [Fintype V] {G : Graph V} [DecidableRel G.hard] {b k : ℕ}
    {d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)} {J : Shelf V}

/-- Lifting the temporal alignment of actual edits to the exact
per-query path condition of the LP compiler. -/
theorem reload_paths (gen : Lookup.Generated G b k d J L)
    (graph : P.G = G) (budget : P.B = k / den G) (time : D.tape.N ≤ L.length)
    (edits : ∀ j, D.active A r j → ∀ q : Pair h (j := j),
      Lookup.Aligned G b k d L (queryKey h j q)
        (since (D := D) (A := A) (r := r) L j) (D.raw A r j).Y) :
    Paths (reload_ready h L) := by
  intro j a u mem
  let q : Pair h (j := j) := ⟨u,mem⟩
  let U := D.raw A r j
  have bound : U.N ≤ D.tape.N := Nat.sub_le ..
  have obs : (fun i => ((reload h L).raw A r j).forest i u) =
      fun i => L.read (L.length-U.N+i) (queryKey h j q) :=
    funext (raw_read h L j time q)
  change Net.Path P.G P.B U.N U.Y (fun i => ((reload h L).raw A r j).forest i u)
  rw [obs,graph,budget]
  apply gen.path (edits j a q) (Nat.sub_add_cancel (bound.trans time)).le
  intro i hi
  exact (h.current j a).feed.grows i (i+1) (Nat.le_succ i) hi

end Polylog.Fund.Sheet
