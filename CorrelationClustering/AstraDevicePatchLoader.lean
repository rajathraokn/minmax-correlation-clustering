import CorrelationClustering.AstraDeviceRunHeavy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R]

/-- Resume an existing computation at a verified intermediate state. -/
theorem cut_run {p : Table P} {a b d : Config P} {i j : ℕ}
    (run : Stops p a d i) (pre : drive p j a = some b) :
    ∃ k, i = j+k ∧ Stops p b d k := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (stops_space run pre).1
  obtain ⟨h,g⟩ := run
  rw [hk,drive_join _ pre] at h
  exact ⟨k,hk,h,g⟩

def patchLoader (p : Table P) (q : Table Q) (next : P → Q)
    (r : Table R) (entry : R) (resume : P) :=
  seqTable (seqTable p r (fun _ => entry)) (seqTable p q next) (fun _ => .inl resume)

/-- Run a loader with a cheaper input representation, patch the tapes
and resume at the old loader's exit. Only pay for the loader once. -/
theorem patch_loader {p : Table P} {q : Table Q} {r : Table R} (next : P → Q)
    {a b c d : Config P} {out : Config (P ⊕ Q)} {u v : R} {i j l m : ℕ}
    (old : Stops p a b i) (fresh : Stops p c d j)
    (patch : Stops r (u,d.2) (v,b.2) l)
    (run : Stops (seqTable p q next) (liftCfg Sum.inl a) out m) :
    ∃ t, t+i = j+l+2+m ∧ Stops (patchLoader p q next r u b.1)
      (liftCfg Sum.inl (liftCfg Sum.inl c)) (liftCfg Sum.inr out) t := by
  have pre := lift_steps p (seqTable p q next) Sum.inl (left_step p q next) old.1
  obtain ⟨k,hk,tail⟩ := cut_run run pre
  refine ⟨j+1+l+1+k,by omega,?_⟩
  exact seq_stops (q := seqTable p q next) (fun _ => .inl b.1)
    (seq_stops (q := r) (fun _ => u) fresh patch) tail

def parkPair (push : Bool) : Table Bool
  | false,_ =>
    let op := if push then Edit.push false else Edit.pop
    some (true,.stay,.stay,op,op)
  | true,_ => none

def patchPair (p : Table P) (u : P) :=
  seqTable (parkPair true) (seqTable (guardTable p) (parkPair false) (fun _ => false))
    (fun _ => .inl (.start u))

theorem patch_pair {p : Table P} {u v : P} {x y a b : Tape} {i : ℕ}
    (h : Stops p (u,x,y,[],[]) (v,a,b,[],[]) i) (s t z w : Tape) :
    Stops (patchPair p u) (.inl false,protect x s,protect y t,z,w)
      (.inr (.inr true),protect a s,protect b t,z,w) (5*i+6) := by
  have one : Stops (parkPair true) (false,protect x s,protect y t,z,w)
      (true,protect x s,protect y t,false::z,false::w) 1 := ⟨rfl,rfl⟩
  have two : Stops (parkPair false) (false,protect a s,protect b t,false::z,false::w)
      (true,protect a s,protect b t,z,w) 1 := ⟨rfl,rfl⟩
  rw [show 5*i+6 = 1+1+(5*i+2+1+1) by omega]
  exact seq_stops (q := seqTable (guardTable p) (parkPair false) (fun _ => false))
    (fun _ => .inl (.start u)) one
    (seq_stops (q := parkPair false) (fun _ => false) (boxed_stops (s,t,z,w) h) two)

attribute [local instance] recordFinite

set_option synthInstance.maxSize 3072 in
def rescaleJob (r : Table R) (u : R) :=
  patchLoader unrollJob (guardTable (layerMachine callLeaf (.inl (.inl .start))))
    (fun _ => .start (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))))
    (patchPair r u) (.inl false) .done

theorem scale_allowance (hn : 0 < n) (read : Query (Fin n)) (r Y : ℕ) :
    500*(n+Y+1)+8 ≤ heavyLimit read r Y := by
  let k := (startWord n r).1.1
  have pos : 0 < k := by unfold k; rw [(startWord_spec n r).1]; exact Nat.succ_pos _
  have g : 0 < passBudget n*k := by unfold passBudget; positivity
  have l := Nat.le_mul_of_pos_right (5*n+16) g
  have h : Y ≤ scaleTime Y := by unfold scaleTime; norm_num; omega
  change _ ≤ 558*nodeCost read Y _ (passBudget n*k) []
  dsimp only [nodeCost,stageTime]
  omega

theorem scale_grows (n Z : ℕ) :
    Z ≤ heavyZ (rounds n) Z ∧
      (scaleTape Z).length ≤ (scaleTape (heavyZ (rounds n) Z)).length := by
  have h : Z ≤ heavyZ (rounds n) Z :=
    Nat.le_mul_of_pos_left Z (by unfold rounds; positivity)
  have := Nat.size_le_size h
  simp only [scaleTape,protect_length,field_length]
  omega

set_option synthInstance.maxSize 3072 in
set_option maxHeartbeats 3200000 in
theorem patched_heavy (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r m Z : ℕ) (a t z : Tape) {p : Table R} {u v : R} {l : ℕ}
    (patch : Stops p (u,unary n,scaleTape Z,[],[])
      (v,unary n,scaleTape (heavyZ (rounds n) Z),[],[]) l)
    (cost : l ≤ 100*(n+heavyZ (rounds n) Z+1)) :
    let k := (startWord n r).1.1
    let Y := (scaleWord k Z).1.2.2
    let out := (retainExecute (List.nodup_finRange n) B k 1 S m Y read).1
    let d := heavyInput read S B r m Y
    let ids := (List.finRange n).map (sourceValue out.val)
    ∃ i ≤ 57*heavyLimit read r Y+7, Stops (rescaleJob p u)
      (.inl (.inl .beginLoad),a,t,z,false::jobTape (d.1,scaleTape Z,d.2.2))
      (.inr (.inr (.done (.inr (.inr .done)))),false::a,false::t,false::z,protect (writtenIds ids []) []) i := by
  intro k Y out d ids
  have y : Y = heavyZ (rounds n) Z := by unfold Y k; rw [(startWord_spec n r).1,scaleWord_eq]
  rw [← y] at patch cost
  let fresh := (d.1,scaleTape Z,d.2.2)
  have le : unrollTime fresh ≤ unrollTime d := by
    have e : d.2.1 = scaleTape Y := rfl
    have g := (scale_grows n Z).2
    rw [← y] at g
    dsimp only [unrollTime,fresh]
    rw [e]
    omega
  obtain ⟨i,hi,h⟩ := run_heavy hn read S B r m Y a t z
  have s := patch_pair patch a t (protect d.2.2.1 z) (protect d.2.2.2 [])
  obtain ⟨j,hj,h'⟩ := patch_loader
    (q := guardTable (layerMachine callLeaf (.inl (.inl .start))))
    (fun _ => .start (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))))
    (unroll_job d a t z) (unroll_job fresh a t z) s h
  have cap := scale_allowance hn read r Y
  exact ⟨j,by omega,h'⟩

#print axioms cut_run
#print axioms patch_loader
#print axioms patch_pair
#print axioms scale_allowance
#print axioms scale_grows
#print axioms patched_heavy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
