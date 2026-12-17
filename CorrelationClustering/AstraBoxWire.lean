import CorrelationClustering.AstraBoxAddresses

namespace CorrelationClustering.Astra.UnitBox

def wirePair (a t : List Bool) :=
  a.flatMap (fun b => [true,b]) ++ [false] ++ t

def wireSplit : List Bool → List Bool × List Bool
  | true::b::xs => let p := wireSplit xs; (b::p.1,p.2)
  | false::t => ([],t)
  | _ => ([],[])

theorem wire_split (a t : List Bool) : wireSplit (wirePair a t) = (a,t) := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change wireSplit (true::b::wirePair a t) = _
    rw [wireSplit,ih]

def wireNat : List Bool → ℕ
  | [] => 0
  | b::xs => b.toNat + 2 * wireNat xs

theorem wire_nat (n : ℕ) : wireNat n.bits = n := by
  induction n using Nat.binaryRec'
  · simp [wireNat]
  · rename_i b n h ih
    rw [Nat.bits_append_bit n b h,wireNat,ih]
    cases b <;> simp [Nat.bit,Nat.add_comm]

def wireRat (q : ℚ) :=
  wirePair (decide (q.num < 0)::q.num.natAbs.bits) q.den.bits

def readRatWord (x : List Bool) : ℚ :=
  let p := wireSplit x
  let m := (wireNat p.1.tail : ℤ)
  mkRat (if p.1.head?.getD false then -m else m) (wireNat p.2)

theorem wire_rat (q : ℚ) : readRatWord (wireRat q) = q := by
  simp only [readRatWord,wireRat,wire_split,List.tail_cons,List.head?_cons,
    Option.getD_some,wire_nat,decide_eq_true_eq]
  have h : (if q.num < 0 then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num := by
    split <;> omega
  rw [h,Rat.mkRat_self]

def wireRow : List ℚ → List Bool
  | [] => []
  | q::qs => true::wirePair (wireRat q) (wireRow qs)

def wireCell : ℕ → List Bool → ℚ
  | 0,true::t => readRatWord (wireSplit t).1
  | i+1,true::t => wireCell i (wireSplit t).2
  | _,_ => 0

theorem wire_cell (qs : List ℚ) (i : ℕ) :
    wireCell i (wireRow qs) = qs[i]?.getD 0 := by
  induction qs generalizing i with
  | nil => cases i <;> rfl
  | cons q qs ih =>
    cases i <;> simp [wireRow,wireCell,wire_split,wire_rat,ih]

def pointWord {n : ℕ} (B : ℕ) (x : Fin n → ℚ) :=
  wirePair B.bits (true::wireRow (List.ofFn x))

def readPointWord (w : List Bool) : Option (ℕ × (ℕ → ℚ)) :=
  let p := wireSplit w
  match p.2 with
  | true::row => some (wireNat p.1,fun i => wireCell i row)
  | _ => none

/-- Exact LP reply with a tagged row on success and the caller's suffix. -/
def WireResult (ks : List KeyInput) (t out : List Bool) : Prop :=
  match selectJob (numberJobs ks) with
  | none => out = wirePair [] t
  | some a =>
    let q := jobFace a.2
    ∃ x : Fin q.cols → ℚ, out = wirePair (pointWord a.1 x) t ∧
      ∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)

theorem wire_point {n : ℕ} (B : ℕ) (x : Fin n → ℚ) :
    readPointWord (pointWord B x) = some (B,pointAt x) := by
  have eq : (fun i => wireCell i (wireRow (List.ofFn x))) = pointAt x := by
    funext i
    exact (wire_cell _ i).trans (point_at x i).symm
  simp only [readPointWord,pointWord,wire_split,wire_nat,eq]

#print axioms wire_split
#print axioms wire_nat
#print axioms wire_rat
#print axioms wire_cell
#print axioms wire_point
end CorrelationClustering.Astra.UnitBox
