import Polylog.Votes

namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Turing
open UnitBox (Word)

def blanks (n : ℕ) := List.replicate n ([] : Word)

def input (p : Word × ℕ) := WordList.Fold.pack (WordList.encode (blanks p.2)) p.1 []

def output (p : Bool × List Bool) := pairBits ([p.1],code p.2)

variable (ask : Word → Bool)
def answers (p : Word × ℕ) := (test ask p.1 [],history ask p.1 p.2)
noncomputable def compute := WordList.Fold.run (step ask) (5*Polynomial.X+2)
def first (x : Word) := pairBits (WordList.Fold.context x,[])
noncomputable def run (x : Word) := pairBits ([ask (first x)],compute ask x)

theorem compute_eq (p : Word × ℕ) :
    compute ask (input p) = code (history ask p.1 p.2) := by
  let ws := blanks p.2
  have n : ws.length = p.2 := List.length_replicate ..
  have le : p.2 ≤ (WordList.encode ws).length := n.symm.trans_le (WordList.length_le_encode ws)
  rw [compute,input,WordList.Fold.run_encode _ _ _ _ _ (4*p.2)]
  · rw [folded,n]
  · intro j
    rw [folded,code_length,history_length]
    exact Nat.mul_le_mul_left _ ((List.length_take_le' _ _).trans n.le)
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,WordList.Fold.length_pack,List.length_nil]
    unfold ws at le
    omega

theorem run_eq (p : Word × ℕ) : run ask (input p) = output (answers ask p) := by
  rw [run,compute_eq,first,input,WordList.Fold.context_pack]
  rfl

variable (machine : PolyComputes (fun x => [ask x]))

noncomputable def run_machine : PolyComputes (run ask) :=
  ((WordList.Fold.context_computes.pair (const_computes [])).comp machine).pair
    (WordList.Fold.run_computes (step_machine ask machine) (5*Polynomial.X+2))

noncomputable def scanMachine :
    TM2ComputableInPolyTime input output (answers ask) :=
  (run_machine ask machine).reencode input output (run_eq ask)

include machine in
theorem polynomial_scan : Nonempty (TM2ComputableInPolyTime input output (answers ask)) :=
  ⟨scanMachine ask machine⟩

theorem answers_length (p : Word × ℕ) : (answers ask p).2.length = p.2 :=
  history_length ask p.1 p.2

def Realized (p : Word × ℕ) (a : Bool × List Bool) :=
  Nonempty (TM2OutputsInTime (run_machine ask machine).program.machine (input p)
    (some (output a)) ((run_machine ask machine).time.eval (input p).length))

theorem answers_outputs (p : Word × ℕ) : Realized ask machine p (answers ask p) := by
  rw [Realized,← run_eq]
  exact ⟨(run_machine ask machine).outputs _⟩

end Polylog.Exact.Votes
