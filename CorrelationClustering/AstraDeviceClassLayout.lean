import CorrelationClustering.AstraDeviceClassFanRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classRows : List (ClassTask n) → Tape → Tape
  | [], z => z
  | d::ds, z =>
    let row := rowInput id none d.1.1.val.rows []
    classRows ds (protect row.reverse (protect (wordBits (some d.2)) (true::z)))

theorem class_layout (U : Finset (Fin n)) (ds : List (ClassTask n)) (a z v : Tape) :
    gatherFeed (classArgs U) (fun _ => true) ds a z v =
      (repeatedMask true (unary n) ds.length a,[false],classRows ds z,
        repeatedMask false (packedMask U) ds.length v) := by
  induction ds generalizing a z v with
  | nil => rfl
  | cons d ds ih =>
    rw [gatherFeed,ih]
    rfl

#print axioms class_layout
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classCompact (U : Finset (Fin n)) (ds : List (ClassTask n)) (t z v : Tape) :=
  (unary ds.length ++ [false],false::t,protect (packedMask U) (classRows ds (false::z)),v)

theorem class_expand (U : Finset (Fin n)) (ds : List (ClassTask n)) (t z v : Tape) :
    Stops classFan (.again,classCompact U ds t z v)
      (.done,classInput U ds (unary n) t z v) (classFanCost ds.length n) := by
  have r := class_fan_run ds.length (packedMask U) (false::t) (classRows ds (false::z)) v
  rw [show (packedMask U).length = n by simp [packedMask]] at r
  simp only [classInput,classFeed,class_layout]
  exact r

#print axioms class_expand
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_fan_cost (m n : ℕ) (hn : 0 < n) (len : m ≤ n) :
    classFanCost m n + 1 ≤ passBudget n := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  unfold classFanCost
  nlinarith [Nat.mul_le_mul_right (6*n+4) len,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms class_fan_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
