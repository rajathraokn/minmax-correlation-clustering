import CorrelationClustering.AstraDeviceTrialInc

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem trial_clear (e : Bool) (x a t z v : Tape) :
    drive trialTable (2*x.length+1) (.clear e,protect x a,t,z,v) =
      some (.done,(if e then a else false::a),t,z,v) := by
  induction x with
  | nil => cases e <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

def trialEnd (c : ℕ) (pending : Bool) (j : ℕ) :=
  if c = 0 ∨ pending then 2*j.size+1+2 else 3

theorem trial_finish (c : ℕ) (w : Bool) (j : ℕ) (a t z v : Tape) :
    drive trialTable (trialEnd c w j)
      (.next w,protect j.bits a,t,unary c ++ false::z,false::v) =
      some (.done,emitWord c (trialValue w j []) a,t,unary c ++ false::z,v) := by
  have g (e : Bool) := trial_clear e j.bits a t (unary c ++ false::z) v
  simp only [Nat.size_eq_bits_len] at g
  cases c with
  | zero => cases w <;> exact g true
  | succ c =>
    cases w with
    | false =>
      rw [trialValue,if_neg (by decide : ¬ false = true),emitWord,if_neg (Nat.succ_ne_zero _),
        Nat.bit1_bits]
      rfl
    | true =>
      simp only [trialValue,if_true,emitWord,if_neg (Nat.succ_ne_zero _),Nat.zero_bits]
      exact g false

def trialTime (c : ℕ) : Bool → ℕ → Tape → ℕ
  | w,j,[] => trialEnd c w j
  | w,j,b::bs =>
    if w && !b then trialInc j+(trialInc (j+1)+trialTime c true (j+2) bs)+2
    else trialInc j+trialTime c false (j+1) bs+2

theorem trial_step (c : ℕ) (w : Bool) (j : ℕ) (bs a t z v : Tape) :
    drive trialTable (trialTime c w j bs)
      (.next w,protect j.bits a,t,unary c ++ false::z,protect bs v) =
      some (.done,emitWord c (trialValue w j bs) a,t,unary c ++ false::z,v) := by
  induction bs generalizing j w with
  | nil => exact trial_finish c w j a t z v
  | cons b bs ih =>
    let u := unary c ++ false::z
    have h : drive trialTable 2 (.next w,protect j.bits a,t,u,protect (b::bs) v) =
        some (.begin (if w && !b then .missed else .hit),protect j.bits a,t,u,protect bs v) := rfl
    rw [trialTime,trialValue]
    split
    · rename_i e
      rw [if_pos e] at h
      rw [Nat.add_comm _ 2,drive_join _ h,drive_join _ (trial_inc .missed j a t u (protect bs v)),
        trialResume,drive_join _ (trial_inc .again (j+1) a t u (protect bs v))]
      exact ih true (j+2)
    · rename_i e
      rw [if_neg e] at h
      rw [Nat.add_comm _ 2,drive_join _ h,drive_join _ (trial_inc .hit j a t u (protect bs v))]
      exact ih false (j+1)

theorem trial_run (c : ℕ) (bs a t z v : Tape) :
    Stops trialTable (.start,a,t,unary c ++ false::z,protect bs v)
      (.done,emitWord c (trialValue true 0 bs) a,t,unary c ++ false::z,v)
      (trialTime c true 0 bs+1) := by
  have g := trial_step c true 0 bs a t z v
  have e : (0:ℕ).bits = [] := by simp
  rw [e] at g
  exact ⟨g,rfl⟩

#print axioms trial_clear
#print axioms trial_finish
#print axioms trial_step
#print axioms trial_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
