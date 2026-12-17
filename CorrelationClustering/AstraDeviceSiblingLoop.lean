import CorrelationClustering.AstraDeviceCarryResult

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev SiblingInput := Tape × Tape × Tape

def SiblingInput.fill (d : SiblingInput) (x : Tape) : Four Tape := (d.1,d.2.1,x,d.2.2)

def siblingStep {Q : Type} [Fintype Q] (p : Table Q) :=
  seqTable (guardTable p) carryResult (fun _ => .start)

theorem sibling_step {Q : Type} [Fintype Q] {p : Table Q} {entry final : Q}
    {d : SiblingInput} {x y : Tape} {i : ℕ}
    (h : Stops p (entry,d.fill x) (final,[],y,[],[]) i) (a t z v : Tape) :
    Stops (siblingStep p) (.inl (.start entry),protect d.1 a,protect d.2.1 t,protect x z,protect d.2.2 v)
      (.inr .done,a,t,protect y z,v) (5*i+2+1+(6*y.length+2)) := by
  exact seq_stops (q := carryResult) (fun _ => .start) (boxed_stops (a,t,z,v) h)
    (carry_result y a t z v)

def siblingLoop {Q : Type} [Fintype Q] (p : Table Q) (entry : Q) :=
  series (siblingStep p) (.inl (.start entry))

def siblingFeed {α : Type} (arg : α → SiblingInput) (ds : List α) (x : Tape) : Four Tape :=
  (seriesAux (fun d => protect (arg d).1) ds [],
   seriesFeed (fun d => protect (arg d).2.1) ds [],
   protect x [],seriesAux (fun d => protect (arg d).2.2) ds [])

def siblingTime {α : Type} (fee : α → ℕ) (cap : ℕ) (ds : List α) :=
  (ds.map (fun d => 5*fee d+6*cap+7)).sum + 1

theorem sibling_loop {α β Q : Type} [Fintype Q] (p : Table Q) (entry : Q)
    (arg : α → SiblingInput) (value : α → β) (acc : List β → Tape)
    (fee : α → ℕ) (N cap : ℕ)
    (size : ∀ (prev : List β), prev.length ≤ N → (acc prev).length ≤ cap)
    (run : ∀ d (prev : List β), prev.length < N → ∃ i ≤ fee d, ∃ q,
      Stops p (entry,(arg d).fill (acc prev)) (q,[],acc (prev ++ [value d]),[],[]) i)
    (ds : List α) (prev : List β) (len : prev.length + ds.length ≤ N) :
    ∃ i ≤ siblingTime fee cap ds,
      Stops (siblingLoop p entry) (.inr false,siblingFeed arg ds (acc prev))
        (.inr true,[],[],protect (acc (prev ++ ds.map value)) [],[]) i := by
  induction ds generalizing prev with
  | nil =>
    rw [List.map_nil,List.append_nil]
    exact ⟨1,by simp [siblingTime],rfl,rfl⟩
  | cons d ds ih =>
    rw [List.length_cons] at len
    obtain ⟨i,hi,q,h⟩ := run d prev (by omega)
    have len' : (prev ++ [value d]).length + ds.length ≤ N := by simp; omega
    obtain ⟨j,hj,g⟩ := ih (prev ++ [value d]) len'
    rw [List.append_assoc,List.singleton_append] at g
    have bill := size (prev ++ [value d]) (by omega)
    have step₁ := sibling_step h (seriesAux (fun d => protect (arg d).1) ds [])
      (seriesFeed (fun d => protect (arg d).2.1) ds []) []
      (seriesAux (fun d => protect (arg d).2.2) ds [])
    refine ⟨5*i+2+1+(6*(acc (prev ++ [value d])).length+2)+2+j,?_,?_⟩
    · simp only [siblingTime,List.map_cons,List.sum_cons] at hj ⊢
      omega
    · exact stops_after (series_one step₁) g

#print axioms sibling_step
#print axioms sibling_loop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
