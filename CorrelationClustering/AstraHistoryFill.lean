import CorrelationClustering.AstraHistoryLoop

namespace CorrelationClustering.Astra.Exec.Bits.History
variable {w : ℕ}

def contents (base : ℕ) (s : Tape) : Image w := fun i =>
  if base ≤ i.val then (s[i.val-base]?).getD false else false

theorem contents_cons (i : Addr w) (b : Bool) (s : Tape) :
    contents i.val (b::s) = Function.update (contents (i.val+1) s) i b := by
  funext j
  by_cases e : j = i
  · subst j
    simp [contents]
  rw [Function.update_of_ne e]
  have ne : j.val ≠ i.val := fun h => e (Fin.ext h)
  by_cases lt : j.val < i.val
  · simp [contents,not_le.mpr lt,show ¬i.val+1 ≤ j.val by omega]
  have h : i.val+1 ≤ j.val := by omega
  simp [contents,h,show i.val ≤ j.val by omega,
    show j.val-i.val = j.val-(i.val+1)+1 by omega]

/-- Seed the flat memory from a sequential initial tape. -/
def fill (w : ℕ) : ℕ → Tape → Tape × ℕ
  | _, [] => ([],1)
  | base, b::bs =>
    let a := adc w base 1 0
    let t := fill w a.1 bs
    let z := writeField w base (b::t.1)
    (z.1,t.2+(a.2+z.2+2))

theorem fill_spec (w base : ℕ) (s : Tape) (fit : base+s.length < 2^w) :
    let z := fill w base s
    Holds (contents (w := w) base s) z.1 ∧ z.1.length = s.length*(w+1) ∧
    z.2 = s.length*(2*w+2)+1 := by
  induction s generalizing base with
  | nil =>
    have e : contents (w := w) base [] = fun _ => false := by funext i; simp [contents]
    simp [fill,e,blank]
  | cons b s ih =>
    rw [List.length_cons] at fit
    let i : Addr w := ⟨base,by omega⟩
    obtain ⟨ok,len,fee⟩ := ih (base+1) (by omega)
    have h := put ok i b
    rw [← contents_cons i] at h
    have a := adc_spec w base 1 0 i.isLt (by omega) (by decide)
    simp only [fill,a,add_zero,writeField_eq,List.length_append,field_length,List.length_cons,
      len,fee,Nat.succ_mul]
    exact ⟨h,by omega,by omega⟩

#print axioms contents_cons
#print axioms fill_spec
end CorrelationClustering.Astra.Exec.Bits.History
