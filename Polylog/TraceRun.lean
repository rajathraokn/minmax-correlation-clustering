import Polylog.MatchRun

/-! Every paid reader with single-valued replies consumes one fixed prefix on success. A valid partial tape either ends at a request or contains that entire prefix. The prefix length need not equal the recursive work bound. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)

section
variable {J A X : Type} {F : J → Read J A A} {legal : J → A → Prop} {r : Read J A X}
    {x : X} {n : ℕ}

def Single (legal : J → A → Prop) :=
  ∀ ⦃j a b⦄, legal j a → legal j b → a = b

theorem fixed_prefix (one : Single legal) (paid : Paid F legal r x n) :
    ∃ u : List A, (∀ t, r (u ++ t) = .ok (x,t)) ∧
      ∀ h, Valid legal r h → (∃ j, r h = .error j) ∨ ∃ t, h = u ++ t := by
  induction paid with
  | @done X r x eq => exact ⟨[],eq,fun h _ => .inr ⟨h,rfl⟩⟩
  | @demand X r x j a m n req ok _ _ _ ih =>
    obtain ⟨u,done,next⟩ := ih
    refine ⟨a::u,fun t => done t,?_⟩
    intro h valid
    cases h with
    | nil => exact .inl ⟨j,req⟩
    | cons b l =>
      have same := one (valid [] b l j rfl req) ok
      subst b
      have tail : Valid legal (fun t => r (a::t)) l := by
        intro w c v k cut fail
        exact valid (a::w) c v k (by rw [cut]; rfl) fail
      rcases next l tail with failed | ⟨t,rfl⟩
      · exact .inl failed
      · exact .inr ⟨t,rfl⟩

theorem replay_single {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)
    (root : Request V) (cap : Ledger V) : Single (Replay.proper P read root cap) :=
  fun _ _ _ a b => Replay.unique_reply a b
end

/-! Count replies by active keys, never by all candidate keys. In a complete batch the chronological replies and the matched ledger are a sufficient representation of the answer table. -/

section
open Replay Replay.Matched

variable {V I J : Type} [DecidableEq I] {q : I → Query J V}
    {active : I → Bool} {request : I → Ledger V → J} {l : List I} {s : Ledger V}
    {x : Matched.Table I V} {u : List (Replay.Answer V)}

def tableValue (l : List I) (s : Ledger V) (u : List (Replay.Answer V)) : Matched.Table I V :=
  (Matched.lookup (l.zip u),lastBook s (l.zip u))

theorem matched (rule : Simple q active request) (done : gather q l s u = .ok (x,[])) :
    u.length = (l.filter active).length ∧ tableValue (l.filter active) s u = x := by
  let keys := l.filter active
  have eq : report request keys s [] u = .ok (x,[]) :=
    (rule.gather_eq l s u).symm.trans done
  unfold report at eq
  dsimp only at eq
  cases drop : keys.drop u.length with
  | cons i is => rw [drop] at eq; contradiction
  | nil =>
    rw [drop] at eq
    change Except.ok (tableValue keys s u,u.drop keys.length) = Except.ok (ε := J) (x,[]) at eq
    have result := Prod.mk.inj (Except.ok.inj eq)
    exact ⟨Nat.le_antisymm (List.drop_eq_nil_iff.mp result.2)
      (List.drop_eq_nil_iff.mp drop),result.1⟩
end

/-! Prove the batch implementation once on arbitrary tapes. On a certified execution the caller can then treat the returned rows as a fixed opaque word with a proven lookup law. -/

section
open Replay Replay.Matched

variable {V I J : Type} [DecidableEq I] {q : I → Query J V}
    {active : I → Bool} {request : I → Ledger V → J} {l : List I} {s : Ledger V}
    {x : Matched.Table I V} {F : J → Parser J V (Replay.Answer V)}
    {legal : J → Replay.Answer V → Prop} {n : ℕ}

def Encodes (job : J → Word) (ans : Replay.Answer V → Word) (code : List (Replay.Answer V) → Word)
    (request : I → Ledger V → J) (keys : List I) (s : Ledger V) (f : Word → Word) :=
  ∀ h, f (listKey ans h) =
    match keys.drop h.length with
    | [] => valueWord (code (h.take keys.length)) (listKey ans (h.drop keys.length))
    | i::_ => true :: job (request i (lastBook s (keys.zip h)))

theorem gathered (one : Single legal) (rule : Simple q active request)
    (cover : Covers F legal (gather q l s) x n)
    {job : J → Word} {ans : Replay.Answer V → Word} {code : List (Replay.Answer V) → Word}
    {f : Word → Word} (enc : Encodes job ans code request (l.filter active) s f) :
    ∃ u : List (Replay.Answer V), u.length = (l.filter active).length ∧
      tableValue (l.filter active) s u = x ∧ Runs job ans legal (gather q l s) x (code u) f := by
  obtain ⟨_,_,p⟩ := cover
  obtain ⟨u,done,partial_tape⟩ := fixed_prefix one p
  have complete : gather q l s u = .ok (x,[]) := by simpa only [List.append_nil] using done []
  obtain ⟨size,eq⟩ := matched rule complete
  refine ⟨u,size,eq,?_⟩
  intro h valid
  rcases partial_tape h valid with ⟨j,fail⟩ | ⟨t,rfl⟩
  · refine .inl ⟨j,fail,?_⟩
    rw [rule.gather_eq,report] at fail
    dsimp only at fail
    rw [enc h]
    cases miss : (l.filter active).drop h.length with
    | nil => rw [miss] at fail; contradiction
    | cons i is =>
      rw [miss] at fail
      cases fail
      rfl
  · refine .inr ⟨u,t,rfl,done,?_⟩
    have enough : (l.filter active).length ≤ (u ++ t).length := by
      rw [List.length_append,size]
      exact Nat.le_add_right _ _
    rw [enc (u ++ t),List.drop_eq_nil_of_le enough,← size,List.take_left,List.drop_left]
end

end Polylog.Exact.ReadBits
