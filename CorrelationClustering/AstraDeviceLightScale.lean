import CorrelationClustering.AstraDeviceRescale

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem field_double (x : ℕ) (hx : x ≠ 0) :
    scaleTape (2*x) = true::false::scaleTape x := by
  have h : (2*x).size = x.size+1 := by
    simpa [Nat.shiftLeft_eq,mul_comm] using Nat.size_shiftLeft hx 1
  unfold scaleTape
  rw [h,Bits.field,show 2*x%2 = 0 by omega,show 2*x/2 = x by omega]
  rfl

inductive WidePC where
  | start | data (k : Fin 20) | tag (k : Fin 20) | done
  deriving Fintype

def widen : Table WidePC
  | .start,(_,some true,_,_) => some (.data 19,.stay,.stay,.stay,.stay)
  | .start,(_,some false,_,_) => some (.done,.stay,.stay,.stay,.stay)
  | .data k,_ =>
    if k.val = 0 then some (.done,.stay,.stay,.stay,.stay)
    else some (.tag ⟨k.val-1,by omega⟩,.stay,.push false,.stay,.stay)
  | .tag k,_ => some (.data k,.stay,.push true,.stay,.stay)
  | _,_ => none

theorem widen_steps (k x : ℕ) (hk : k < 20) (hx : x ≠ 0) (a : Tape) :
    Stops widen (.data ⟨k,hk⟩,a,scaleTape x,[],[]) (.done,a,scaleTape (2^k*x),[],[]) (2*k+1) := by
  induction k generalizing x with
  | zero => rw [pow_zero,one_mul]; exact ⟨rfl,rfl⟩
  | succ k ih =>
    have h := ih (2*x) (by omega) (by positivity)
    rw [field_double x hx,← mul_assoc,← pow_succ] at h
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    exact h

theorem widen_run (x : ℕ) (a : Tape) :
    ∃ i ≤ 40, Stops widen (.start,a,scaleTape x,[],[])
      (.done,a,scaleTape (524288*x),[],[]) i := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · rw [mul_zero]
    unfold scaleTape
    rw [Nat.size_zero]
    exact ⟨1,by decide,rfl,rfl⟩
  have h := widen_steps 19 x (by decide) hx.ne' a
  have e : drive widen 1 (.start,a,scaleTape x,[],[]) =
      some (.data 19,a,scaleTape x,[],[]) := by
    unfold scaleTape
    rw [size_half x hx,Bits.field]
    rfl
  exact ⟨40,le_rfl,stops_after e h⟩

def lightScale := seqTable (seqTable beginHeavy timesTable (fun _ => .outer))
  (seqTable writeBinary (seqTable forgetFactor widen (fun _ => .start)) (fun _ => .inl false))
    (fun _ => .inl .outer)

def lightEntry := initialPC lightScale (.inl (.inl (.inl (.inl .copy))))

theorem light_scale (hn : 0 < n) (Z : ℕ) :
    ∃ i ≤ 100*(n+rounds n*Z+1), Stops lightScale
      (lightEntry,unary n,scaleTape Z,[],[])
      (.inr (.inr (.inr .done)),unary n,scaleTape (lightZ (rounds n) Z),[],[]) i := by
  let k := rounds n
  let a := unary k ++ false::unary n
  obtain ⟨i,hi,h⟩ := begin_heavy hn Z
  obtain ⟨j,hj,g⟩ := times_run k Z (unary n)
  obtain ⟨l,hl,f⟩ := binary_run (k*Z) a
  obtain ⟨m,hm,r⟩ := widen_run (k*Z) (unary n)
  have tail := seq_stops (q := widen) (fun _ => .start)
    (forget_factor k (unary n) (scaleTape (k*Z))) r
  have left := seq_stops (q := timesTable) (fun _ => .outer) h g
  have right := seq_stops (q := seqTable forgetFactor widen (fun _ => .start)) (fun _ => .inl false) f tail
  have cap := rounds_le hn
  have le : Z ≤ k*Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [lightZ,mul_assoc]
  refine ⟨i+1+j+1+(l+1+(k+1+1+m)),?_,seq_stops
    (q := seqTable writeBinary (seqTable forgetFactor widen (fun _ => .start)) (fun _ => .inl false))
    (fun _ => .inl .outer) left right⟩
  unfold k at *
  omega

#print axioms field_double
#print axioms widen_steps
#print axioms widen_run
#print axioms light_scale
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
