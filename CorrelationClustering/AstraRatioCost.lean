import CorrelationClustering.AstraRatioCode

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
open Code

def Small (H : ℕ) (x : Term) := x.1 ≤ H ∧ x.2.1 ≤ H ∧ x.2.2 ≤ H

theorem form_mass {H : ℕ} (big : 1 ≤ H) (xs : List Term) (ok : ∀ x ∈ xs, Small H x) :
    let t := form xs
    t.2.2.mass ≤ (xs.length+1)*(H+2) ∧
    t.1.mass ≤ (xs.length+1)^2*(2*H+8) ∧ t.2.1.mass ≤ (xs.length+1)^2*(2*H+8) := by
  induction xs with
  | nil => simp [form,mass]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ok x List.mem_cons_self
    obtain ⟨d,l,r⟩ := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have y : num x ≤ H := by unfold num; split <;> omega
    have z : den x ≤ H := by unfold den; split <;> omega
    have plus (u v : Code) : (u+v).mass = u.mass+v.mass+1 := rfl
    have times (u v : Code) : (u*v).mass = u.mass+v.mass+1 := rfl
    simp only [form,List.length_cons,plus,times,mass]
    have extra : (xs.length+1)^2*(2*H+8)+(xs.length+1)*(H+2)+2*H+5 ≤
        (xs.length+1+1)^2*(2*H+8) := by nlinarith
    rw [Nat.succ_mul (xs.length+1) (H+2)]
    omega

theorem check_cost {H : ℕ} (big : 16 ≤ H) (xs : List Term)
    (len : xs.length ≤ H) (ok : ∀ x ∈ xs, Small H x) : (check xs).2 ≤ H^27 := by
  have two : 2 ≤ H := by omega
  obtain ⟨_,l,r⟩ := form_mass (by omega : 1 ≤ H) xs ok
  have bound : (xs.length+1)^2*(2*H+8) ≤ H^6 := by
    have a : xs.length+1 ≤ H^2 := by nlinarith
    have b : 2*H+8 ≤ H^2 := by nlinarith
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) b).trans_eq (by ring)
  have pay (e : Code) (le : e.mass ≤ H^6) :
      e.run.2 ≤ H^24 ∧ e.run.1.size ≤ H^6 := by
    obtain ⟨eq,c⟩ := (show Code.Fits H e 6 from ⟨two,le⟩).cost
    rw [eq]
    exact ⟨c,(Nat.size_le.mpr e.digits).trans le⟩
  obtain ⟨a,b⟩ := pay _ (l.trans bound)
  obtain ⟨c,d⟩ := pay _ (r.trans bound)
  have e := max_le b d
  have t := Rate.plus two (Rate.times (Rate.small (show 8 ≤ H by omega)) (Rate.small len))
    (Rate.small two)
  have u := Rate.times (Rate.small (show 3 ≤ H by omega)) e
  have cost := Rate.plus two (Rate.plus two (Rate.plus two a c) u) t
  simp only [check,add_assoc] at cost ⊢
  exact cost

#print axioms form_mass
#print axioms check_cost
end CorrelationClustering.Astra.Exec.Bits.Ratio
