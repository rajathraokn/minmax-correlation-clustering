import CorrelationClustering.AstraDeviceHalves

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive DuplicatePC where
  | copy | first | second | done
  deriving Fintype

def duplicateCount : Table DuplicatePC
  | .copy, (some true,_,_,_) => some (.copy,.pop,.stay,.push true,.push true)
  | .copy, (none,_,_,_) => some (.first,.stay,.stay,.stay,.stay)
  | .first, (_,_,some true,_) => some (.first,.push true,.stay,.pop,.stay)
  | .first, (_,_,none,_) => some (.second,.push false,.stay,.stay,.stay)
  | .second, (_,_,_,some true) => some (.second,.push true,.stay,.stay,.pop)
  | .second, (_,_,_,none) => some (.done,.stay,.stay,.stay,.push false)
  | _, _ => none

theorem dup_count_scan (n m : ℕ) (t : Tape) :
    drive duplicateCount (n+1) (.copy,unary n,t,unary m,unary m) =
      some (.first,[],t,unary (m+n),unary (m+n)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (m+1)

theorem dup_count_restore (n : ℕ) (a t v : Tape) :
    drive duplicateCount (n+1) (.first,a,t,unary n,v) =
      some (.second,false::(unary n ++ a),t,[],v) ∧
    drive duplicateCount (n+1) (.second,a,t,[],unary n) =
      some (.done,unary n ++ a,t,[],[false]) := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [halves_unary_snoc]
    exact ih (true::a)

theorem dup_count (n : ℕ) (t : Tape) :
    Stops duplicateCount (.copy,unary n,t,[],[])
      (.done,unary n ++ false::unary n,t,[],[false]) (3*(n+1)) := by
  have h := dup_count_scan n 0 t
  have e := (dup_count_restore n [] t (unary n)).1
  rw [List.append_nil] at e
  rw [Nat.zero_add,show unary 0 = [] by rfl] at h
  refine ⟨?_,rfl⟩
  rw [show 3*(n+1) = n+1+(n+1+(n+1)) by omega,drive_join _ h,drive_join _ e]
  exact (dup_count_restore n _ t []).2

def promoteCount : Table Bool
  | false, (_,_,some false,_) => some (false,.push true,.stay,.pop,.stay)
  | false, (_,_,none,_) => some (true,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem promote_count (k : ℕ) (a t : Tape) :
    Stops promoteCount (false,a,t,List.replicate k false,[])
      (true,unary k ++ a,t,[],[]) (k+1) := by
  induction k generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [halves_unary_snoc]
    exact ih (true::a)

theorem count_rounds (hn : 0 < n) : n.size = rounds n := by
  apply Nat.le_antisymm (Nat.size_le.mpr (rounds_spec n hn).2.2.1)
  unfold rounds
  apply Nat.succ_le_of_lt
  rw [Nat.lt_size,Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn.ne'

def leadCount : Table Bool
  | false, _ => some (true,.push false,.stay,.stay,.stay)
  | _, _ => none

def makeCount := seqTable leadCount promoteCount (fun _ => false)

def computeRounds := seqTable duplicateCount (seqTable halves makeCount (fun _ => .inl false))
  (fun _ => .inl .test)

theorem compute_rounds (hn : 0 < n) (t : Tape) :
    ∃ i ≤ 10*n+12, Stops computeRounds (.inl .copy,unary n,t,[],[])
      (.inr (.inr (.inr true)),unary (rounds n) ++ false::unary n,t,[],[]) i := by
  obtain ⟨i,hi,h⟩ := halves_loop n (unary n) t [] [] n le_rfl
  rw [List.append_nil,count_rounds hn] at h
  have run : Stops halves _ _ i := ⟨h,halves_step_done _ _ _ _⟩
  have cap := rounds_le hn
  refine ⟨3*(n+1)+1+(i+1+(1+1+(rounds n+1))),by omega,?_⟩
  have s : Stops leadCount (false,unary n,t,List.replicate (rounds n) false,[])
      (true,false::unary n,t,List.replicate (rounds n) false,[]) 1 := ⟨rfl,rfl⟩
  exact seq_stops (q := seqTable halves makeCount (fun _ => .inl false)) (fun _ => .inl .test) (dup_count n t)
    (seq_stops (q := makeCount) (fun _ => .inl false) run
      (seq_stops (q := promoteCount) (fun _ => false) s (promote_count (rounds n) (false::unary n) t)))

theorem read_scale (Z : ℕ) (a : Tape) :
    ∃ i ≤ 8*Z+2, Stops scaleTable (.scan,a,scaleTape Z,[],[])
      (.done,a,unary Z ++ [false],[],[]) i := by
  have g := scale_scan (Bits.field Z.size Z) a [] []
  rw [field_length] at g
  have d := scale_digits Z.size Z (Nat.lt_size_self Z) a [] []
  have cost (w x : ℕ) : digitTime w x ≤ 3*(x+w) := by
    induction w generalizing x with
    | zero => simp [digitTime]
    | succ w ih =>
      rw [digitTime]
      have := ih (x/2)
      omega
  have l : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
  have := cost Z.size Z
  refine ⟨2*Z.size+1+(digitTime Z.size Z+1),by omega,?_,rfl⟩
  unfold scaleTape
  rw [drive_join _ g,drive_join _ d]
  rfl

def beginHeavy := seqTable computeRounds scaleTable (fun _ => .scan)

theorem begin_heavy (hn : 0 < n) (Z : ℕ) :
    ∃ i ≤ 10*n+8*Z+15, Stops beginHeavy (.inl (.inl .copy),unary n,scaleTape Z,[],[])
      (.inr .done,unary (rounds n) ++ false::unary n,unary Z ++ [false],[],[]) i := by
  obtain ⟨i,hi,h⟩ := compute_rounds hn (scaleTape Z)
  obtain ⟨j,hj,g⟩ := read_scale Z (unary (rounds n) ++ false::unary n)
  exact ⟨i+1+j,by omega,seq_stops (q := scaleTable) (fun _ => .scan) h g⟩

#print axioms dup_count_scan
#print axioms dup_count_restore
#print axioms dup_count
#print axioms promote_count
#print axioms count_rounds
#print axioms compute_rounds
#print axioms read_scale
#print axioms begin_heavy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
