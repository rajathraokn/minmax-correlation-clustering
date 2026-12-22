import Polylog.Measure
import Polylog.Pass

/-! Every completed pass either certifies a verdict, or inserts
some child addresses and records one failure. Local conditions on
these updates imply the generic cache invariant. -/
namespace Polylog.Work.Journal
open Motion
variable {A : Scale} {S T : Journal}

inductive Adds (A : Scale) : Journal → Journal → Prop
  | none (S : Journal) : Adds A S S
  | more {S T : Journal} {a : Route} {u : Digit} : Adds A S T → a ∈ T.routes →
      Route.Admissible A (Route.frame A a) u → Adds A S (T.add a u)

theorem Adds.preserve (h : Adds A S T) (valid : S.Valid A) :
    T.Valid A ∧ S.failures = T.failures := by
  induction h with
  | none => exact ⟨valid,rfl⟩
  | more _ mem ok ih => exact ⟨ih.1.extend mem ok,ih.2⟩

def stampAt (A : Scale) (a : Route) (j : ℕ) (r : Reading) :=
  let b := (Route.frame A a).b A j
  stamp (allowance b r.z A.L) b r.now r.size

/-- At each previously failed observation on this same record and
level, the old stamp is strictly smaller. This is the comparison
supplied by Table.advance using the retained packet. -/
def Advanced (A : Scale) (S : Journal) (a : Route) (j : ℕ) (r : Reading) :=
  ∀ x ∈ S.failures, x.1 = a → x.2.1 = j →
    ∃ s : Reading, (Route.frame A a).Seen A j s ∧ x = report A a j s ∧
      r.start = s.start ∧ r.z = s.z ∧ stampAt A a j s < stampAt A a j r

theorem Advanced.newer {a : Route} {j : ℕ} {r : Reading}
    (h : Advanced A S a j r) (v : (Route.frame A a).Valid A) :
    (S.archive A).Newer (report A a j r) := by
  intro x mem same level
  obtain ⟨s,seen,rfl,ht,hz,lt⟩ := h x mem same level
  apply Frame.index_strict v seen ht hz
  unfold stampAt at lt
  rw [hz] at lt
  exact lt

inductive Interrupted (A : Scale) (S : Journal) : Journal → Prop
  | failed {U : Journal} {a : Route} {j : ℕ} {r : Reading} :
      Adds A S U → a ∈ U.routes → j ≤ (Route.frame A a).m →
      0 < (Route.frame A a).s A j → (Route.frame A a).Seen A j r →
      Advanced A S a j r → Interrupted A S (U.record (report A a j r))

theorem Interrupted.progress (p : Interrupted A S T) (v : S.Valid A) :
    T.Valid A ∧ S.failures ⊆ T.failures ∧ ∃ k ∈ T.failures, (S.archive A).Newer k := by
  cases p with
  | @failed U a j r add m le live obs new =>
    obtain ⟨valid,eq⟩ := add.preserve v
    exact ⟨valid.reject m le live obs,fun _ h => Finset.mem_insert_of_mem (eq ▸ h),
      _,Finset.mem_insert_self ..,new.newer (valid.closed.valid m)⟩

end Polylog.Work.Journal

namespace Polylog.Work
variable {S O : Type}

structure Driver (S O : Type) where
  step : S → O ⊕ S
  start : S
  log : S → Journal
  inv : S → Prop

namespace Driver
variable (D : Driver S O) (A : Scale)
def engine : Engine S O Route where
  pass := D.step
  init := D.start
  view s := (D.log s).archive A
  inv s := D.inv s ∧ (D.log s).Valid A
  H := A.H
  b := A.cost
  M := A.rootSize
  T := A.tags

structure Valid (good : O → Prop) : Prop where
  scale : A.Valid
  empty : D.log D.start = Journal.start
  start : D.inv D.start
  final : ∀ s, D.inv s → ∀ o, D.step s = .inl o → good o
  restart : ∀ s, D.inv s → ∀ t, D.step s = .inr t →
    D.inv t ∧ Journal.Interrupted A (D.log s) (D.log t)

variable {D A} {good : O → Prop}
theorem Valid.checked (p : D.Valid A good) : (D.engine A).Valid good := by
  refine ⟨⟨p.start,?_⟩,fun _ h => h.2.bounded,fun s h => p.final s h.1,?_⟩
  · change (D.log D.start).Valid A
    rw [p.empty]
    exact Journal.init p.scale
  · intro s h t eq
    obtain ⟨inv,next⟩ := p.restart s h.1 t eq
    obtain ⟨ok,sub,new⟩ := next.progress h.2
    exact ⟨⟨inv,ok⟩,sub,new⟩

theorem Valid.terminates {n e : ℕ} (p : D.Valid (chooseScale n e) good)
    (hn : 0 < n) (he : 0 < e) :
    ∃ k ≤ (16*n^2)^(28*(2^e+150)+5), ∃ out, drive D.step k D.start = some out ∧ good out :=
  ⟨_,sweep_bound hn he,p.checked.done⟩

end Driver
end Polylog.Work
