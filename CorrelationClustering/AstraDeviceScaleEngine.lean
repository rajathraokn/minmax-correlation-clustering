import CorrelationClustering.AstraDeviceBeginHeavy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def forgetFactor : Table Bool
  | false,(some true,_,_,_) => some (false,.pop,.stay,.stay,.stay)
  | false,(some false,_,_,_) => some (true,.pop,.stay,.stay,.stay)
  | _,_ => none

theorem forget_factor (k : ℕ) (a t : Tape) :
    Stops forgetFactor (false,unary k ++ false::a,t,[],[]) (true,a,t,[],[]) (k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih

theorem heavy_numeric (k Z : ℕ) (hk : 0 < k) :
    Z ≤ k*Z ∧ k*Z ≤ heavyZ k Z ∧ k*(k*Z) = heavyZ k Z := by
  unfold heavyZ
  rw [sq,mul_assoc]
  exact ⟨Nat.le_mul_of_pos_left _ hk,Nat.le_mul_of_pos_left _ hk,rfl⟩

variable {P Q : Type} [Fintype P] [Fintype Q]

def timesTwice (p : Table P) (u : P) := seqTable p p (fun _ => u)

def scaleEngine (p : Table P) (u : P) (q : Table Q) (v : Q) :=
  seqTable (seqTable beginHeavy (timesTwice p u) (fun _ => .inl u))
    (seqTable q forgetFactor (fun _ => false)) (fun _ => .inl v)

theorem scale_engine (hn : 0 < n) (Z : ℕ) {p : Table P} {u w : P} {q : Table Q} {v y : Q}
    (mul : ∀ k x : ℕ, ∀ a : Tape, ∃ i ≤ 8*(k*x+x+1),
      Stops p (u,unary k ++ false::a,unary x ++ [false],[],[])
        (w,unary k ++ false::a,unary (k*x) ++ [false],[],[]) i)
    (enc : ∀ x : ℕ, ∀ a : Tape, ∃ i ≤ 20*(x+1),
      Stops q (v,a,unary x ++ [false],[],[]) (y,a,scaleTape x,[],[]) i) :
    ∃ i ≤ 100*(n+heavyZ (rounds n) Z+1), Stops (scaleEngine p u q v)
      (.inl (.inl (.inl (.inl .copy))),unary n,scaleTape Z,[],[])
      (.inr (.inr true),unary n,scaleTape (heavyZ (rounds n) Z),[],[]) i := by
  let k := rounds n
  let a := unary k ++ false::unary n
  have cap := rounds_le hn
  obtain ⟨small,mid,e⟩ := heavy_numeric k Z (Nat.succ_pos _)
  obtain ⟨i,hi,h⟩ := begin_heavy hn Z
  obtain ⟨j,hj,g⟩ := mul k Z (unary n)
  obtain ⟨l,hl,f⟩ := mul k (k*Z) (unary n)
  rw [e] at hl f
  obtain ⟨m,hm,r⟩ := enc (heavyZ k Z) a
  have left := seq_stops (q := timesTwice p u) (fun _ => .inl u) h
    (seq_stops (q := p) (fun _ => u) g f)
  have right := seq_stops (q := forgetFactor) (fun _ => false) r
    (forget_factor k (unary n) (scaleTape (heavyZ k Z)))
  refine ⟨i+1+(j+1+l)+1+(m+1+(k+1)),?_,seq_stops
    (q := seqTable q forgetFactor (fun _ => false)) (fun _ => .inl v) left right⟩
  unfold k at *
  omega

#print axioms forget_factor
#print axioms heavy_numeric
#print axioms scale_engine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
