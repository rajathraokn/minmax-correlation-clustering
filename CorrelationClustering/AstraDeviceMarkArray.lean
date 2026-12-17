import CorrelationClustering.AstraDeviceChildFromWords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive ArrayPC where
  | start | next | read | tag | back | done
  deriving Fintype, DecidableEq

/-- The second stack holds a unary width. Move it to the fourth stack
and back for each word, using the empty third stack to detect the end. -/
def markArray : Table ArrayPC
  | .start, _ => some (.next,.push false,.stay,.stay,.push false)
  | .next, (_,_,some _,_) => some (.read,.push false,.stay,.stay,.stay)
  | .next, (_,some true,none,_) => some (.next,.stay,.pop,.stay,.stay)
  | .next, (_,some false,none,_) => some (.done,.stay,.pop,.stay,.pop)
  | .read, (_,some true,some b,_) => some (.tag,.push b,.pop,.pop,.push true)
  | .tag, _ => some (.read,.push true,.stay,.stay,.stay)
  | .read, (_,some false,_,_) => some (.back,.push true,.stay,.stay,.stay)
  | .back, (_,_,_,some true) => some (.back,.stay,.push true,.stay,.pop)
  | .back, (_,_,_,some false) => some (.next,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem array_finish (w : ℕ) (a t v : Tape) :
    drive markArray (w+1) (.next,a,unary w ++ false::t,[],false::v) =
      some (.done,a,t,[],v) := by
  induction w with
  | zero => rfl
  | succ w ih => exact ih

theorem array_read (x y a t r v : Tape) :
    drive markArray (2*x.length+1)
      (.read,protect y a,unary x.length ++ false::t,x ++ r,v) =
    some (.back,true::protect (x.reverse ++ y) a,false::t,r,unary x.length ++ v) := by
  induction x generalizing y v with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega,halves_unary_snoc x.length v]
    exact ih (b::y) (true::v)

theorem array_back (w : ℕ) (a t r v : Tape) :
    drive markArray (w+1) (.back,a,t,r,unary w ++ false::v) =
      some (.next,a,unary w ++ t,r,false::v) := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih =>
    rw [halves_unary_snoc w t]
    exact ih (true::t)

theorem array_row (x a t r v : Tape) (pos : 0 < x.length) :
    drive markArray (3*x.length+3)
      (.next,a,unary x.length ++ false::t,x.reverse ++ r,false::v) =
    some (.next,true::protect x a,unary x.length ++ false::t,r,false::v) := by
  have h : drive markArray 1 (.next,a,unary x.length ++ false::t,x.reverse ++ r,false::v) =
      some (.read,protect [] a,unary x.length ++ false::t,x.reverse ++ r,false::v) := by
    cases hx : x.reverse with
    | nil => simp at hx; simp [hx] at pos
    | cons => cases x <;> rfl
  have e := array_read x.reverse [] a t r (false::v)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at e
  rw [show 3*x.length+3 = 1+((2*x.length+1)+(x.length+1)) by omega,
    drive_join markArray h,drive_join markArray e]
  exact array_back _ _ _ _ _

def arrayPrefix : List Tape → Tape → Tape
  | [], a => a
  | x :: xs, a => true :: protect x (arrayPrefix xs a)

theorem array_prefix (xs : List Tape) (a : Tape) :
    arrayPrefix xs (false::a) = opackMarked xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [arrayPrefix,opackMarked,ih]

theorem array_loop (w : ℕ) (pos : 0 < w) (xs : List Tape)
    (len : ∀ x ∈ xs, x.length = w) (a t r v : Tape) :
    drive markArray (xs.length*(3*w+3))
      (.next,a,unary w ++ false::t,xs.flatten.reverse ++ r,false::v) =
    some (.next,arrayPrefix xs a,unary w ++ false::t,r,false::v) := by
  induction xs generalizing r with
  | nil => simp [drive,arrayPrefix]
  | cons x xs ih =>
    have e := len x List.mem_cons_self
    have run := ih (fun y hy => len y (List.mem_cons_of_mem _ hy)) (x.reverse ++ r)
    rw [List.flatten_cons,List.reverse_append,List.append_assoc,List.length_cons,
      Nat.succ_mul,drive_join markArray run,arrayPrefix,← e]
    exact array_row _ _ _ _ _ (by omega)

def arrayTime (m w : ℕ) := 1+m*(3*w+3)+(w+1)

theorem array_run (w : ℕ) (pos : 0 < w) (xs : List Tape)
    (len : ∀ x ∈ xs, x.length = w) (a t v : Tape) :
    Stops markArray (.start,a,unary w ++ false::t,xs.flatten.reverse,v)
      (.done,opackMarked xs a,t,[],v) (arrayTime xs.length w) := by
  have e := array_loop w pos xs len (false::a) t [] v
  rw [List.append_nil,array_prefix] at e
  have init : drive markArray 1 (.start,a,unary w ++ false::t,xs.flatten.reverse,v) =
      some (.next,false::a,unary w ++ false::t,xs.flatten.reverse,false::v) := by rfl
  refine ⟨?_,rfl⟩
  rw [arrayTime,Nat.add_assoc,drive_join markArray init,drive_join markArray e]
  exact array_finish _ _ _ _

#print axioms array_finish
#print axioms array_read
#print axioms array_back
#print axioms array_row
#print axioms array_prefix
#print axioms array_loop
#print axioms array_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
