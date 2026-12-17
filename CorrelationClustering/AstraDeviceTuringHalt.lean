import Mathlib.Computability.TMComputable
import CorrelationClustering.AstraDeviceDenseBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive Jack where
  | one | two | three | four
  deriving Fintype, DecidableEq

abbrev TMView := Four (Option Bool)
abbrev TMLine (Q : Type) := Turing.TM2.Stmt (fun _ : Jack => Bool) Q TMView
abbrev TMCell (Q : Type) := Turing.TM2.Cfg (fun _ : Jack => Bool) Q TMView

def tmBlank : TMView := (none,none,none,none)

def tmStacks (x : Four Tape) : Jack → Tape
  | .one => x.1
  | .two => x.2.1
  | .three => x.2.2.1
  | .four => x.2.2.2

def tmPatch {Q : Type} (j : Jack) (f : TMView → Edit) (k : TMLine Q) : TMLine Q :=
  .branch (fun s => match f s with | .pop => true | _ => false)
    (.pop j (fun s _ => s) k)
    (.branch (fun s => match f s with | .push _ => true | _ => false)
      (.push j (fun s => match f s with | .push b => b | _ => false) k) k)

theorem turing_edit {Q : Type} (j : Jack) (f : TMView → Edit) (k : TMLine Q)
    (s : TMView) (x : Jack → Tape) :
    Turing.TM2.stepAux (tmPatch j f k) s x =
      Turing.TM2.stepAux k s (Function.update x j (edit (f s) (x j))) := by
  cases h : f s <;> simp only [tmPatch,Turing.TM2.stepAux,h,cond_false,cond_true,edit]
  rw [Function.update_eq_self]

theorem turing_stacks (a t z v : Tape) (i j k l : Edit) :
    Function.update (Function.update (Function.update (Function.update
      (tmStacks (a,t,z,v)) .one (edit i a)) .two (edit j t)) .three (edit k z))
        .four (edit l v) = tmStacks (edit i a,edit j t,edit k z,edit l v) := by
  funext u
  cases u <;> rfl

def tmIssue {Q : Type} (q : Q) (p : TMView → Option (Q × Four Edit)) : TMLine Q :=
  let r := fun s => (p s).getD (q,.stay,.stay,.stay,.stay)
  .branch (fun s => (p s).isSome)
    (tmPatch .one (fun s => (r s).2.1)
      (tmPatch .two (fun s => (r s).2.2.1)
        (tmPatch .three (fun s => (r s).2.2.2.1)
          (tmPatch .four (fun s => (r s).2.2.2.2)
            (.goto (fun s => (r s).1)))))) (.load (fun _ => tmBlank) .halt)

theorem turing_issue {Q : Type} (q : Q) (p : TMView → Option (Q × Four Edit))
    (s : TMView) (a t z v : Tape) (r : Q) (i j k l : Edit)
    (e : p s = some (r,i,j,k,l)) :
    Turing.TM2.stepAux (tmIssue q p) s (tmStacks (a,t,z,v)) =
      (⟨some r,s,tmStacks (edit i a,edit j t,edit k z,edit l v)⟩ : TMCell Q) := by
  unfold tmIssue
  rw [Turing.TM2.stepAux]
  simp only [e,Option.isSome_some,cond_true,turing_edit,Option.getD_some,Turing.TM2.stepAux]
  exact congrArg (fun x => (⟨some r,s,x⟩ : TMCell Q)) (turing_stacks a t z v i j k l)

def tmCode {Q : Type} [Fintype Q] (p : Table Q) (q : Q) : TMLine Q :=
  .peek .one (fun s b => (b,s.2))
    (.peek .two (fun s b => (s.1,b,s.2.2))
      (.peek .three (fun s b => (s.1,s.2.1,b,s.2.2.2))
        (.peek .four (fun s b => (s.1,s.2.1,s.2.2.1,b))
          (tmIssue q (p q)))))

def tmLive {Q : Type} (x : Config Q) (s : TMView) : TMCell Q :=
  ⟨some x.1,s,tmStacks x.2⟩

def tmTops (x : Four Tape) : TMView :=
  (x.1.head?,x.2.1.head?,x.2.2.1.head?,x.2.2.2.head?)

theorem turing_step {Q : Type} [Fintype Q] (p : Table Q) (x y : Config Q)
    (s : TMView) (h : step p x = some y) :
    Turing.TM2.step (tmCode p) (tmLive x s) = some (tmLive y (tmTops x.2)) := by
  obtain ⟨q,a,t,z,v⟩ := x
  cases e : p q (a.head?,t.head?,z.head?,v.head?) with
  | none => simp [step,e] at h
  | some d =>
    obtain ⟨r,i,j,k,l⟩ := d
    simp only [step,e,Option.some.injEq] at h
    subst y
    exact congrArg some (turing_issue q (p q) _ a t z v r i j k l e)

theorem turing_halt {Q : Type} [Fintype Q] (p : Table Q) (x : Config Q)
    (s : TMView) (h : step p x = none) :
    Turing.TM2.step (tmCode p) (tmLive x s) =
      some (⟨none,tmBlank,tmStacks x.2⟩ : TMCell Q) := by
  obtain ⟨q,a,t,z,v⟩ := x
  cases e : p q (a.head?,t.head?,z.head?,v.head?) with
  | none =>
    change some (Turing.TM2.stepAux (tmIssue q (p q)) (a.head?,t.head?,z.head?,v.head?)
      (tmStacks (a,t,z,v))) = _
    unfold tmIssue
    rw [Turing.TM2.stepAux,e]
    rfl
  | some d => obtain ⟨r,i,j,k,l⟩ := d; simp [step,e] at h

#print axioms turing_edit
#print axioms turing_stacks
#print axioms turing_issue
#print axioms turing_step
#print axioms turing_halt
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
