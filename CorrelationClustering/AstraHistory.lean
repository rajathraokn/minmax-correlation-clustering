import CorrelationClustering.AstraTapeWriter

namespace CorrelationClustering.Astra.Exec.Bits.History

/-- Flat log, newest first. Each record is a fixed-width address
followed by one payload bit. A missing address reads false. -/
def seek (key : Tape) : Tape → Tape → Bool → Bool × ℕ
  | [], _, _ => (false,1)
  | b::bs, [], hit =>
    if hit then (b,1) else
    let z := seek key bs key true
    (z.1,z.2+1)
  | b::bs, a::as', hit =>
    let z := seek key bs as' (hit && a == b)
    (z.1,z.2+1)

theorem seek_record (key x y : Tape) (b : Bool) (tail : Tape) (hit : Bool)
    (len : x.length = y.length) :
    seek key (y ++ b::tail) x hit =
      let z := if hit && x == y then (b,1) else
        ((seek key tail key true).1,(seek key tail key true).2+1)
      (z.1,z.2+x.length) := by
  induction x generalizing y hit with
  | nil =>
    cases y <;> simp_all [seek]
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons c ys =>
      have h := ih ys (hit && a == c) (by simpa using len)
      simp only [List.cons_append,seek,h,List.length_cons]
      have eq : (hit && (a::xs == c::ys)) = ((hit && a == c) && xs == ys) := by
        simp [Bool.and_assoc]
      rw [eq]
      simp only [← Nat.add_assoc]

abbrev Addr (w : ℕ) := Fin (2^w)
abbrev Image (w : ℕ) := Addr w → Bool
variable {w : ℕ}

def Holds (mem : Image w) (h : Tape) : Prop :=
  ∀ i : Addr w, let key := field w i.val
    (seek key h key true).1 = mem i ∧ (seek key h key true).2 ≤ h.length+1

theorem blank : Holds (w := w) (fun _ => false) [] := by
  intro i
  simp [seek]

theorem put {mem : Image w} {h : Tape} (ok : Holds mem h) (i : Addr w) (b : Bool) :
    Holds (Function.update mem i b) (field w i.val ++ b::h) := by
  intro j
  have eq : (field w j.val == field w i.val) = decide (j = i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun e => Fin.ext (field_prefix w _ _ j.isLt i.isLt [] [] (by rw [e])).1,
      fun e => by rw [e]⟩
  have a := ok j
  dsimp only at a ⊢
  rw [seek_record _ _ _ _ _ _ (by simp [field_length]),eq]
  by_cases e : j = i
  · subst j
    simp [field_length]
    omega
  · simp [e,Function.update_of_ne e,a.1,field_length]
    omega

#print axioms seek_record
#print axioms put
end CorrelationClustering.Astra.Exec.Bits.History
