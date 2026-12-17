import CorrelationClustering.AstraDigitStream

namespace CorrelationClustering.Astra.Exec.Bits

/-- A chain occupies consecutive positive addresses above base. Each record
carries one payload bit and the previous head, with zero reserved for nil. -/
def chain (w base : ℕ) : StreamBits → (ℕ × StreamBits) × ℕ
  | [] => ((base,[]),0)
  | b::bs =>
    let t := chain w base bs
    let a := adc w t.1.1 1 0
    ((a.1,b :: putDigits w t.1.1 t.1.2),t.2+(a.2+2*w+2))

def linkTest (w x y : ℕ) :=
  compareLE w x y 0 && compareLE w y x 0

/-- Linear traversal. Check that the supplied head agrees with each link,
and that the final pointer returns to the designated base. -/
def unwind (w base : ℕ) : ℕ → ℕ → StreamBits → Option StreamBits × ℕ
  | 0, p, [] => (if linkTest w p base then some [] else none,2*w+1)
  | t+1, p, b::bs =>
    let z := takeDigits bs
    let a := adc w z.1 1 0
    if linkTest w p a.1 then
      let tail := unwind w base t z.1 z.2
      (tail.1.map (b :: ·),tail.2+(a.2+4*w+3))
    else (none,a.2+4*w+3)
  | _, _, _ => (none,1)

theorem linkTest_eq {w x y : ℕ} (a : x < 2^w) (b : y < 2^w) :
    linkTest w x y = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [linkTest,compare_spec _ _ _ 0 a b (by decide),compare_spec _ _ _ 0 b a (by decide),
    Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem chain_spec (w base : ℕ) (s : StreamBits) (room : base+s.length < 2^w) :
    let z := chain w base s
    z.1.1 = base+s.length ∧ z.1.2.length = s.length*(2*w+2) ∧
    z.2 = s.length*(3*w+2) ∧
    unwind w base s.length z.1.1 z.1.2 = (some s,s.length*(5*w+3)+(2*w+1)) := by
  induction s with
  | nil =>
    simp only [List.length_nil,add_zero] at room
    simp [chain,unwind,linkTest_eq room room]
  | cons b bs ih =>
    rw [List.length_cons] at room
    have low : base+bs.length < 2^w := by omega
    obtain ⟨eq,len,cost,read⟩ := ih low
    rw [eq] at read
    have next : base+bs.length+1 < 2^w := by omega
    have add := adc_spec w _ 1 0 low (by omega) (by decide)
    simp only [chain,eq,add,add_zero,List.length_cons,putDigits_length,len,cost,unwind,
      takeDigits_spec _ _ low,linkTest_eq next next,decide_true,if_true,read,Option.map_some,
      Nat.succ_mul,Prod.mk.injEq]
    exact ⟨by omega,by omega,by omega,trivial,by omega⟩

#print axioms chain_spec
end CorrelationClustering.Astra.Exec.Bits
