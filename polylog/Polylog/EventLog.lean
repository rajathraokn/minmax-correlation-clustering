import Polylog.Notebook
import Polylog.Origin

/-! A supplier is determined by the route. An old call inherits its
supplier. A window uses the parent's query, independently of the
choice of window or of the inner epoch. -/
namespace Polylog.Work
abbrev Owner := Option (Route × ℕ × ℕ × ℕ)

namespace Route
variable (A : Scale)

def owner : Route → Owner
  | [] => none
  | u::a => if u.branch = 0 then owner a
    else some (a,u.level,u.outer,(u.branch-1)/A.P)

theorem owner_old (a : Route) (j r t : ℕ) :
    owner A (Digit.old j r t :: a) = owner A a := by
  simp [owner,Digit.old]

theorem owner_window (a : Route) (j r t q : ℕ) {w : ℕ} (le : w < A.P) :
    owner A (Digit.window j r t A.P q w :: a) = some (a,j,r,q) := by
  have pos := Nat.zero_lt_of_lt le
  have eq : (q*A.P+w)/A.P = q := by
    rw [add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt le,zero_add]
  rw [owner,ite_eq_right (by simp [Digit.window])]
  simp [Digit.window,eq]

theorem same_query (a : Route) (j r t s q : ℕ) {w v : ℕ} (hw : w < A.P) (hv : v < A.P) :
    owner A (Digit.window j r t A.P q w :: a) =
      owner A (Digit.window j r s A.P q v :: a) := by
  rw [owner_window A _ _ _ _ _ hw,owner_window A _ _ _ _ _ hv]

end Route
end Polylog.Work

/-! The retained forests can be represented by one append-only list.
An interrupted sweep prepends exactly one replacement. Each former
observation can still be recovered from the appropriate suffix. -/
namespace Polylog.Fund
open Work Shared

abbrev EventLog (V : Type) := List (Owner × Net V)
namespace EventLog
variable {V : Type} (L : EventLog V) (key : Owner) (value : Net V)

def latest (k : Owner) : EventLog V → Net V
  | [] => .empty
  | (x,v)::t => if x = k then v else latest k t

def read (i : ℕ) (k : Owner) := latest k (L.drop (L.length-i))
def save : EventLog V := (key,value)::L

theorem initial (k : Owner) : L.read 0 k = .empty := by
  simp [read,latest]

theorem last (k : Owner) : L.read L.length k = L.latest k := by
  simp [read]

theorem earlier {i : ℕ} (le : i ≤ L.length) (k : Owner) :
    (L.save key value).read i k = L.read i k := by
  unfold read save
  rw [List.length_cons,show L.length+1-i=L.length-i+1 by omega,List.drop_succ_cons]

theorem stored : (L.save key value).latest key = value := by
  simp [save,latest]

theorem unchanged {k : Owner} (ne : key ≠ k) : (L.save key value).latest k = L.latest k := by
  simp [save,latest,ne]

theorem replace {k : Owner} (R : Net V → Net V → Prop)
    (refl : ∀ x, R x x) (ok : key = k → R (L.latest k) value) :
    R (L.latest k) ((L.save key value).latest k) := by
  by_cases eq : key = k
  · subst k
    rw [stored]
    exact ok rfl
  · rw [unchanged _ _ _ eq]
    exact refl _

end EventLog
end Polylog.Fund

namespace Polylog.Fund.EventLog
open Work Shared Finset
variable {V : Type} (L : EventLog V) (G : Graph V) (B : ℚ)

def RootOK := Net.Path G B L.length (fun _ => G.verts) (fun i => L.read i none)

theorem init : RootOK ([] : EventLog V) G B :=
  ⟨Built.start (G := G) (B := B) _,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

variable {L G B} (h : L.RootOK G B)
include h

theorem RootOK.legal : Net.Legal G B G.verts (L.latest none) := by
  rw [← L.last]
  exact Net.Path.legal h le_rfl

theorem RootOK.save {key : Owner} {Q : Net V}
    (patch : key = none → Net.Step G B G.verts (L.latest none) G.verts Q) :
    (L.save key Q).RootOK G B := by
  refine ⟨?_,?_⟩
  · rw [earlier _ _ _ (Nat.zero_le _)]
    exact Net.Path.start h
  · intro i hi
    change i < L.length+1 at hi
    have le : i ≤ L.length := Nat.le_of_lt_succ hi
    rw [earlier _ _ _ le]
    rcases le.eq_or_lt with eq|lt
    · subst i
      change Net.Step G B G.verts (L.read L.length none) G.verts
        ((L.save key Q).read (L.save key Q).length none)
      rw [last,last]
      exact L.replace key Q (fun x y => Net.Step G B G.verts x G.verts y)
        (fun _ => Net.enlarge (Subset.refl _)) patch
    · rw [earlier _ _ _ (show i+1 ≤ L.length from lt)]
      exact Net.Path.next h _ lt

omit h in
def origin (L : EventLog V) (nets : ℕ → ℕ → V × V → Net V) : Origin V :=
  ⟨L.length,fun i => L.read i none,nets⟩

end Polylog.Fund.EventLog
