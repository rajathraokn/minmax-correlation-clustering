import Polylog.DebitSize

namespace Polylog.Exact.Votes.Debit
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold Faces
open UnitBox (Word)

def initWord (x : Word) := pack (BinaryEllipsoidInitial.dummy x) [] (pack [] x [])

noncomputable def cost : Polynomial ℕ := 64*(Polynomial.X+1)^2

noncomputable def build : Word → Word := accum ∘ WordList.Fold.run one cost ∘ initWord

noncomputable def init_machine : PolyComputes initWord :=
  pack_computes BinaryEllipsoidInitial.dummy_computes (const_computes [])
    (pack_computes (const_computes []) id_computes (const_computes []))

noncomputable def machine : PolyComputes build :=
  (init_machine.comp (WordList.Fold.run_computes one_machine cost)).comp accum_computes

theorem init_eq (r : ℕ) : initWord r.bits =
    pack (WordList.encode (blanks r.bits.length)) [] (frame 0 r []) := by
  rw [initWord,BinaryEllipsoidInitial.dummy,WordList.repeatWords_pair]
  rfl

theorem cost_le (r : ℕ) :
    let b := r.bits.length
    let a := frame 0 r []
    let ws := WordList.encode (blanks b)
    2*ws.length + 2*([] : Word).length + room b + 2 ≤ cost.eval (pack ws [] a).length := by
  simp only [cost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,length_pack,List.length_nil,blanks_length,room,
    cellBudget]
  apply le_trans (b := 64*(r.bits.length+1)^2)
  · nlinarith
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem build_eq (r : ℕ) :
    build r.bits = cells (debits 0 (prices r)) := by
  have safe (j : ℕ) :
      (((blanks r.bits.length).take j).foldl (operation one []) (frame 0 r [])).length ≤
        room r.bits.length := by
    unfold blanks
    rw [List.take_replicate]
    exact frame_bound r _ (min_le_right _ _)
  obtain ⟨t,_,eq⟩ := fold_eq r.bits.length 0 r []
  rw [build,Function.comp_apply,Function.comp_apply,init_eq,
    WordList.Fold.run_encode _ _ _ _ _ _ safe (cost_le r),eq,frame,accum_pack,
    List.nil_append,prices,lengths]

end Polylog.Exact.Votes.Debit
