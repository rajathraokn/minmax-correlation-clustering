import CorrelationClustering.AstraDeviceDepthProduct

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem sign_field (w x : ℕ) (h : x < 2^w) :
    residueValue (Bits.field w x) = x := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at h
    exact (show 0 = x by omega)
  | succ w ih =>
    rw [pow_succ] at h
    rw [Bits.field,residueValue,ih (x/2) (by omega)]
    by_cases e : x%2 = 1 <;> simp [e] <;> omega

def signFree (s b nz : Bool) := if s then nz && !b else !(nz && !b)

def signMag (q : RadiusQuery) := Bits.field (radiusWidth q) q.1.num.natAbs

theorem sign_free (q : RadiusQuery) :
    signFree (radiusSign q) (decide (q.1.num < 0))
      (decide (0 < residueValue (signMag q))) = radiusFree q := by
  have bound : q.1.num.natAbs < 2^radiusWidth q :=
    Nat.size_le.mp (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  rw [signMag,sign_field _ _ bound]
  have e : (decide (0 < q.1.num.natAbs) && !decide (q.1.num < 0)) = decide (0 < q.1.num) := by
    by_cases h : q.1.num < 0
    · simp [h,show ¬0 < q.1.num by omega]
    · by_cases eq : q.1.num = 0
      · simp [eq]
      · simp [h,show 0 < q.1.num by omega,show 0 < q.1.num.natAbs by omega]
  unfold signFree radiusFree
  rw [e]
  split
  · rfl
  · by_cases h : 0 < q.1.num
    · rw [decide_eq_true h,decide_eq_false (not_le.mpr h)]; rfl
    · rw [decide_eq_false h,decide_eq_true (le_of_not_gt h)]; rfl

/-- The scan saves only three flags. The fourth tape reverses the magnitude.
    After the sign pass the same input tape supplies denominator fields. -/
inductive SignPC where
  | next | sign | neg (s : Bool)
  | scan (s b nz : Bool) | bit (s b nz : Bool) | tag (s b nz : Bool)
  | back (s : Bool) | copy (s : Bool) | sep | units
  | den | more | pair | data | flag | zero | close | last
  deriving Fintype

def stageSign : Table SignPC
  | .next,(some true,_,_,_) => some (.sign,.pop,.stay,.stay,.push false)
  | .next,(some false,_,_,_) => some (.den,.pop,.stay,.stay,.stay)
  | .sign,(some s,_,_,_) => some (.neg s,.pop,.stay,.push s,.stay)
  | .neg s,(some b,_,_,_) => some (.scan s b false,.pop,.stay,.push true,.stay)
  | .scan s b nz,(some true,_,_,_) => some (.bit s b nz,.pop,.stay,.stay,.stay)
  | .bit s b nz,(some d,_,_,_) => some (.tag s b (nz || d),.pop,.stay,.stay,.push d)
  | .tag s b nz,_ => some (.scan s b nz,.stay,.stay,.stay,.push true)
  | .scan s b nz,(some false,_,_,_) =>
      some (.back s,.pop,.push (signFree s b nz),.stay,.stay)
  | .back s,(_,_,_,some true) => some (.copy s,.stay,.stay,.stay,.pop)
  | .copy s,(_,_,_,some d) => some (.back s,.stay,.push d,.stay,.pop)
  | .back s,(_,_,_,some false) => some (.sep,.stay,.push s,.stay,.pop)
  | .sep,_ => some (.units,.stay,.push false,.stay,.stay)
  | .units,(some true,_,_,_) => some (.units,.pop,.push true,.stay,.stay)
  | .units,(some false,_,_,_) => some (.next,.pop,.push true,.stay,.stay)
  | .den,(some true,_,_,_) => some (.more,.pop,.stay,.push false,.stay)
  | .more,(some true,_,_,_) => some (.pair,.pop,.stay,.push true,.stay)
  | .pair,_ => some (.data,.stay,.stay,.push true,.stay)
  | .data,(some d,_,_,_) => some (.flag,.pop,.stay,.push d,.stay)
  | .flag,_ => some (.zero,.stay,.stay,.push true,.stay)
  | .zero,_ => some (.close,.stay,.stay,.push false,.stay)
  | .close,_ => some (.more,.stay,.stay,.push true,.stay)
  | .more,(some false,_,_,_) => some (.last,.pop,.stay,.push false,.stay)
  | .last,_ => some (.den,.stay,.stay,.push true,.stay)
  | _,_ => none

theorem sign_units (k : ℕ) (a t z v : Tape) :
    drive stageSign (k+1) (.units,unary k ++ false::a,t,z,v) =
      some (.next,a,true::(unary k ++ t),z,v) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have e : unary (k+1) = unary k ++ [true] := List.replicate_add ..
    rw [show unary (k+1) ++ t = unary k ++ true::t by rw [e,List.append_assoc]; rfl]
    exact ih (true::t)

theorem sign_scan (xs : Tape) (s b nz : Bool) (a t z v : Tape) :
    drive stageSign (3*xs.length+1) (.scan s b nz,protect xs a,t,z,v) =
      some (.back s,a,signFree s b (nz || decide (0 < residueValue xs))::t,z,pushChunk xs v) := by
  induction xs generalizing nz v with
  | nil => simp only [residueValue,lt_self_iff_false,decide_false,Bool.or_false]; rfl
  | cons d xs ih =>
    have eq : (nz || decide (0 < residueValue (d::xs))) =
        ((nz || d) || decide (0 < residueValue xs)) := by
      cases nz <;> cases d <;> simp [residueValue]
    rw [eq,show pushChunk (d::xs) v = pushChunk xs (true::d::v) from push_chunk [d] xs v,
      List.length_cons,show 3*(xs.length+1)+1 = 3*xs.length+1+3 by omega]
    exact ih (nz || d) (true::d::v)

theorem sign_back (xs : Tape) (s : Bool) (a t z v : Tape) :
    drive stageSign (2*xs.length+2) (.back s,a,t,z,protect xs v) =
      some (.units,a,false::s::(xs.reverse ++ t),z,v) := by
  induction xs generalizing t with
  | nil => rfl
  | cons d xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    exact ih (d::t)

#print axioms sign_field
#print axioms sign_free
#print axioms sign_units
#print axioms sign_scan
#print axioms sign_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
