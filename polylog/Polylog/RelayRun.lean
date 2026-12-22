import Polylog.TrimRun

/-! Match a batch once. Either hand off the first uncovered key and current ledger or return the entire row table, final ledger and unconsumed suffix. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)

section
def deliverRows (issue : Word → Word) (env missing initial rows rest : Word) :=
  let now := finalBook initial rows
  if decide (missing = []) then valueWord (pairBits (rows,now)) rest
  else true :: issue (pack env (WordList.head missing) now)

noncomputable def deliver_machine {f a b c d e : Word → Word} (issue : PolyComputes f)
    (env : PolyComputes a) (missing : PolyComputes b) (initial : PolyComputes c)
    (rows : PolyComputes d) (rest : PolyComputes e) :
    PolyComputes (fun w => deliverRows f (a w) (b w) (c w) (d w) (e w)) :=
  let now := final_machine initial rows
  let src := pack_computes env (after missing WordList.head_computes) now
  (after missing isEmpty_computes).cond (value_machine (rows.pair now) rest)
    (Compile.prepend true (after src issue))

noncomputable def relay (issue : Word → Word) (env keys initial tape : Word) :=
  deliverRows issue env (trim tape keys) initial (matchRows keys tape) (trim keys tape)

noncomputable def relay_machine {f a b c d : Word → Word} (issue : PolyComputes f)
    (env : PolyComputes a) (keys : PolyComputes b) (initial : PolyComputes c)
    (tape : PolyComputes d) :
    PolyComputes (fun w => relay f (a w) (b w) (c w) (d w)) :=
  deliver_machine issue env (trim_machine tape keys) initial (match_machine keys tape)
    (trim_machine keys tape)
end

/-! The table is paired with the ledger separately so later stages need never rediscover the last row. The encoder imposes no cardinality assumption on either list. -/

section
variable {V I J : Type} [LinearOrder V] (G : Graph V) (key : I → Word)

def tableWord (s : Ledger V) (z : List (I × Replay.Answer V)) :=
  pairBits (listKey (duo key (answer G)) z,book G (lastBook s z))

theorem relay_eq (job : J → Word) (request : I → Ledger V → J)
    (issue : Word → Word) (env : Word) (keys : List I) (s : Ledger V)
    (ok : ∀ i ∈ keys, ∀ t, issue (pack env (key i) (book G t)) = job (request i t)) :
    Encodes job (answer G) (fun u => tableWord G key s (keys.zip u))
      request keys s (relay issue env (listKey key keys) (book G s)) := by
  intro h
  rw [relay,trim_eq,trim_eq,match_eq]
  unfold deliverRows
  dsimp only
  rw [final_eq]
  cases miss : keys.drop h.length with
  | nil =>
    rw [zip_front]
    rfl
  | cons i l =>
    have mem : i ∈ keys := List.mem_of_mem_drop (i := h.length)
      (by rw [miss]; exact List.mem_cons_self ..)
    have nonempty := live_list key i l
    rw [ite_eq_right (by simpa only [decide_eq_true_eq] using nonempty),head_list,ok i mem]
end

/-! Supply the continuation with one concrete row list. Nothing in the running program depends on the existence proof for that list. -/

section
open Replay Replay.Matched

variable {V I J : Type} [LinearOrder V] [DecidableEq I] {q : I → Query J V}
    {active : I → Bool} {request : I → Ledger V → J} {l : List I} {s : Ledger V}
    {x : Matched.Table I V} {F : J → Parser J V (Replay.Answer V)}
    {legal : J → Replay.Answer V → Prop} {n : ℕ}

theorem relay_run (G : Graph V) (key : I → Word) (job : J → Word)
    (issue : Word → Word) (env : Word)
    (one : Single legal) (rule : Simple q active request)
    (cover : Covers F legal (gather q l s) x n)
    (ok : ∀ i ∈ l.filter active, ∀ t, issue (pack env (key i) (book G t)) = job (request i t)) :
    ∃ z : List (I × Replay.Answer V), (Matched.lookup z,lastBook s z) = x ∧
      Runs job (answer G) legal (gather q l s) x (tableWord G key s z)
        (relay issue env (listKey key (l.filter active)) (book G s)) := by
  obtain ⟨u,_,same,run⟩ := gathered one rule cover
    (relay_eq G key job request issue env (l.filter active) s ok)
  exact ⟨(l.filter active).zip u,same,run⟩
end

end Polylog.Exact.ReadBits
