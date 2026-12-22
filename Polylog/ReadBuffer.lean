import Polylog.TimeRead
import Polylog.BufferWord

namespace Polylog.Fund.Packed.TimeRead
open Turing Exact.UnitBox OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine
variable {V : Type} [LinearOrder V] [Fintype V]

def rowsArg (w : Word) : Word :=
  pairBits (extractPrefix w,discardPrefix (discardPrefix w))

def readBuffer : Word → Word := read ∘ rowsArg

noncomputable def buffer_machine : PolyComputes readBuffer :=
  (extractPrefix_computes.pair
    (discardPrefix_computes.comp discardPrefix_computes)).comp read_machine

theorem entry_nonempty (e : Entry V) : entryWord e ≠ [] := by
  intro h
  have len := congrArg List.length h
  rw [entryWord,pair_length,List.length_nil] at len
  omega

def bufferInput (p : Buffer V × ℕ) := pairBits (p.2.bits,bufferWord p.1)

theorem buffer_correct (p : Buffer V × ℕ) :
    readBuffer (bufferInput p) = entryWord (p.1.atTime p.2) := by
  rw [readBuffer,Function.comp_apply,rowsArg,bufferInput,extractPrefix_pairBits,
    discardPrefix_pairBits,bufferWord,pair,discardPrefix_pair]
  exact read_rows entryWord entry_nonempty _ _ _ p.1.size

noncomputable def buffer_access (V : Type) [LinearOrder V] [Fintype V] :
    TM2ComputableInPolyTime (bufferInput (V := V)) entryWord
      (fun p => p.1.atTime p.2) :=
  buffer_machine.reencode bufferInput entryWord buffer_correct

theorem buffer_polynomial (V : Type) [LinearOrder V] [Fintype V] :
    Nonempty (TM2ComputableInPolyTime (bufferInput (V := V)) entryWord
      (fun p => p.1.atTime p.2)) :=
  ⟨buffer_access _⟩

end Polylog.Fund.Packed.TimeRead
