import CorrelationClustering.AstraLinkBits

namespace CorrelationClustering.Astra.Exec.Bits

def passBits (w base : ℕ) (s : StreamBits) :=
  let z := chain w base s
  let t := unwind w base s.length z.1.1 z.1.2
  (t.1,z.2+t.2+s.length)

def chainFee (w : ℕ) := 10*w+8

theorem passBits_spec (w base : ℕ) (s : StreamBits) (room : base+s.length < 2^w) :
    (passBits w base s).1 = some s ∧
    (passBits w base s).2 ≤ (s.length+1)*chainFee w := by
  obtain ⟨_,_,a,b⟩ := chain_spec w base s room
  simp only [passBits,a,b,chainFee]
  exact ⟨trivial,by nlinarith⟩

/-- Each nonempty transfer consumes at least one address. The next base
is incremented by the exact size of the preceding payload. -/
def passes (w : ℕ) : ℕ → List StreamBits → List (Option StreamBits) × ℕ
  | _, [] => ([],0)
  | base, s::ss =>
    let z := passBits w base s
    let a := adc w base s.length 0
    let tail := passes w a.1 ss
    (z.1::tail.1,z.2+a.2+tail.2)

def massBits (ss : List StreamBits) := (ss.map List.length).sum

theorem passes_spec (w : ℕ) (base : ℕ) (ss : List StreamBits)
    (room : base+massBits ss < 2^w) :
    (passes w base ss).1 = ss.map some ∧
    (passes w base ss).2 ≤ (massBits ss + ss.length)*(chainFee w+w) := by
  induction ss generalizing base with
  | nil => simp [passes,massBits]
  | cons s ss ih =>
    have len : massBits (s::ss) = s.length + massBits ss := by simp [massBits]
    rw [len] at room
    have add := adc_spec w base s.length 0 (by omega) (by omega) (by decide)
    obtain ⟨eq,le⟩ := passBits_spec w base s (by omega)
    obtain ⟨t,c⟩ := ih (base+s.length) (by omega)
    simp only [passes,eq,add,add_zero,t,List.map_cons,List.length_cons,len]
    rw [show s.length+massBits ss+(ss.length+1) = (s.length+1)+(massBits ss+ss.length) by omega,add_mul]
    exact ⟨trivial,Nat.add_le_add (by nlinarith) c⟩

#print axioms passBits_spec
#print axioms passes_spec
end CorrelationClustering.Astra.Exec.Bits
