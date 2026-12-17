import CorrelationClustering.AstraDeviceFanRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passPrefix (p : GridPass n) :=
  protect (packedMask p.2).reverse (protect (rowInput id none p.1.val.rows []) [])

theorem pass_prefix (p : GridPass n) (tab : RetainTable n) :
    protect (packedMask p.2).reverse (sharedRows p tab) = passPrefix p ++ commonPool tab := by
  simp [passPrefix,sharedRows,protect,List.append_assoc]

#print axioms pass_prefix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_layout {α : Type} (f : α → GridPass n) (xs : List α)
    (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) (a z v : Tape) :
    gatherFeed (fun i => prepArgs (f i) U c tab) (fun _ => true) xs a z v =
      (repeatedMask true (unary n) xs.length a,[false],
        passStack (wordBits (some c)) (commonPool tab) (xs.map fun i => passPrefix (f i)) z,
        repeatedMask false (packedMask U) xs.length v) := by
  induction xs generalizing a z v with
  | nil => rfl
  | cons i xs ih =>
    rw [gatherFeed,ih]
    simp only [prepArgs,gatherArgs,pass_prefix,List.length_cons,repeatedMask,List.map_cons,
      passStack,List.foldl_cons,pushPass,if_true,Bool.false_eq_true,if_false]

#print axioms row_layout
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rowArgs (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    Four Tape :=
  (protect (wordBits (some c)).reverse (commonPool tab),
    passStream (ps.map passPrefix),[],packedMask U)

def rowCost (ps : List (GridPass n)) (tab : RetainTable n) (c : Fin n) :=
  rowPackCost (wordBits (some c)) (commonPool tab) (ps.map passPrefix)+1+fanCost n ps.length

/-- A single common child pool, one centre and one U mask for the whole
row. The ordered pass list contains only each pass's mask and source rows. -/
theorem row_args (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    Stops assembleRow (.inl .start,rowArgs ps U tab c)
      (.inr .done,compactRow ps U tab c) (rowCost ps tab c) := by
  have g := fan_pack (wordBits (some c)) (commonPool tab) (packedMask U) (ps.map passPrefix)
  simp only [List.length_map,show (packedMask U).length = n by simp [packedMask]] at g
  have eq := congrArg (List.map passPrefix) (List.attach_map_subtype_val ps)
  rw [List.map_map] at eq
  have h := row_layout (fun i : {p // p ∈ ps} => i.val) ps.attach U c tab [] [] []
  simp only [List.length_attach] at h
  simp only [Function.comp_def] at eq
  rw [eq] at h
  unfold compactRow codeFeed
  rw [h]
  exact g

#print axioms row_args
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
