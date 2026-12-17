import CorrelationClustering.AstraDeviceUnpack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem wash_run (f : Bool) (x w y z v : Tape) :
    let a : Config WashPC := ((f,.erase),protect x (protect w.reverse []),y,z,v)
    ∃ k ≤ 2*tapeSize a+4,
      Stops wash a ((f,.done),(if f then x else []),[],w,[]) k := by
  intro a
  obtain ⟨k,b,h⟩ := wash_erase f (protect x (protect w.reverse [])) y z v
  have i := wash_key f x [] (protect w.reverse [])
  have j := wash_word f w.reverse (if f then x.reverse else []) []
  have q := wash_back f [] (if f then x.reverse else []) w
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at i j q
  rw [show (if f then x.reverse else []).reverse = (if f then x else []) by
    cases f <;> simp] at q
  refine ⟨_,?_,stops_after h (stops_after i (stops_after j q))⟩
  simp only [a,tapeSize,protect_length,List.length_reverse,List.length_nil]
  cases f <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_reverse,List.length_nil] <;> omega

#print axioms wash_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def callsChild : BranchPC → Bool
  | .inr (some _) => true
  | _ => false

def washStart : QueryPC → WashPC
  | .inr (.done (.inr q)) => (callsChild q,.erase)
  | _ => (false,.erase)

def cleanEntry := seqTable queryEntry wash washStart

/-- Only the child key and the label word remain. The finite halt state
determines whether the caller should probe the child table. -/
def CleanTrace (U : Finset (Fin n)) (p : GridPass n) (c : Fin n) (k : ℕ) :=
  let t := rowInput id none p.1.val.rows []
  ∃ (label : Option (Fin n)) (f : Bool) (key : Tape),
    Stops cleanEntry (liftCfg Sum.inl (queryInput c t p.2 U))
      (.inr (f,.done),key,[],wordBits label,[]) k ∧
    (f = false → key = []) ∧
    ∀ tab : RetainTable n, (label,if f then (packedProbe c key n (packedTable tab)).1 else c) =
      (retainEntry (List.finRange n) U p tab c).1

theorem clean_entry (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    {k : ℕ} (h : QueryTrace U p c k) :
    ∃ i ≤ 9*k+6*(n+2)^2+5, CleanTrace U p c i := by
  obtain ⟨label,d,run,eq⟩ := h
  let t := rowInput id none p.1.val.rows []
  let out := queryOutput label t d
  let f := callsChild d.1
  obtain ⟨j,hj,hstop⟩ := wash_run f d.2.1 (wordBits label) out.2.2.1 out.2.2.2.1 out.2.2.2.2
  have g := seq_stops (q := wash) washStart run hstop
  refine ⟨_,?_,label,f,_,g,?_,?_⟩
  · have size := query_space p U c k out run.1
    change j ≤ 2*tapeSize out+4 at hj
    omega
  · intro no
    rw [if_neg (by simp [no])]
  · intro tab
    rw [← eq tab]
    unfold f
    rcases d with ⟨q,a,b,u,v⟩
    rcases q with q | (_ | q) <;> rfl

#print axioms clean_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
