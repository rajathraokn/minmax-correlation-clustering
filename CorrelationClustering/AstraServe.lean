import CorrelationClustering.AstraIssue

namespace CorrelationClustering.Astra.Exec
open Bits
variable {n : ℕ}

def serveFrom (G : SignedGraph (Fin n)) (r : ℕ) : List ℕ → List Tape × ℕ
  | [] => ([],0)
  | b::bs =>
    let z := issue G r b
    let t := serveFrom G r bs
    (z.1::t.1,z.2+t.2)

theorem serveFrom_spec (G : SignedGraph (Fin n)) (r : ℕ) (bs : List ℕ) :
    let ss := (bs.map (budgetSource G r)).map Read.encode
    (serveFrom G r bs).1 = ss ∧
    (serveFrom G r bs).2 ≤ 2*massBits ss+bs.length*issueCap n r := by
  induction bs with
  | nil => simp [serveFrom,massBits]
  | cons b bs ih =>
    obtain ⟨eq,le⟩ := issue_spec G r b
    have mass (s : Tape) (ss : List Tape) : massBits (s::ss) = s.length + massBits ss := by
      simp [massBits]
    simp only [serveFrom,eq,ih.1,List.map_cons,List.length_cons,mass,Nat.succ_mul]
    exact ⟨trivial,by have := ih.2; omega⟩

open Rate in
theorem issue_power (n r : ℕ) : issueCap n r ≤ (n+524288)^(4*r+25) := by
  let N := n+524288
  have two : 2 ≤ N := by unfold N; omega
  have g : genCap n r ≤ N^(4*r+16) := by
    refine le_trans ?_ (scan_power n r)
    rw [mul_add]
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have a : (r+1)*(n^2+1)^r ≤ N^(4*r+16) := by
    apply le_trans _ g
    unfold genCap
    omega
  have b := (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans a
  have c := times (times b (Nat.pow_le_pow_left (by unfold N; omega : n+1 ≤ N) 4))
    (small (by unfold N; omega : 16 ≤ N))
  have h := plus two (plus two (plus two g a) c) (by simp : 1 ≤ N^0)
  exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))

def serve (G : SignedGraph (Fin n)) (r : ℕ) := serveFrom G r (List.range (n+1))

theorem serve_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (serve G r).1 = inputTapes G r ∧
    (serve G r).2 ≤ (n+524288)^(384*r+1925) := by
  obtain ⟨eq,le⟩ := serveFrom_spec G r (List.range (n+1))
  have same : ((List.range (n+1)).map (budgetSource G r)).map Read.encode = inputTapes G r :=
    (input_eq G r).symm
  rw [same,List.length_range] at le
  have two : 2 ≤ n+524288 := by omega
  have a := Rate.times (Rate.small two) ((Nat.le_add_right _ _).trans (inputTapes_le G r))
  have b := Rate.times (Rate.small (show n+1 ≤ n+524288 by omega)) (issue_power n r)
  exact ⟨eq.trans same,le.trans ((Rate.plus two a b).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))⟩

#print axioms serveFrom_spec
#print axioms issue_power
#print axioms serve_spec
end CorrelationClustering.Astra.Exec
