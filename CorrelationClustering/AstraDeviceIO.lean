import CorrelationClustering.AstraDevice
import CorrelationClustering.AstraPackedTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Encode a relation by one framed n-bit membership vector per vertex.
The positive and negative relations occupy separate stacks. -/
def relationBits {n : ℕ} (f : Fin n → Finset (Fin n)) :=
  framed packedMask ((List.finRange n).map f)

theorem relation_injective {n : ℕ} :
    Function.Injective (relationBits (n := n)) := by
  have pref : Prefix (packedMask (n := n)) (fun _ => True) := by
    intro x y _ _ u v h
    have same : packedMask x = packedMask y := by
      have z := congrArg (List.take n) h
      have front (P : Finset (Fin n)) (s : Tape) :
          (packedMask P ++ s).take n = packedMask P := by
        have len : (packedMask P).length = n := by simp [packedMask]
        have cut : (packedMask P ++ s).take (packedMask P).length = packedMask P := List.take_left
        rwa [len] at cut
      rwa [front,front] at z
    rw [same] at h
    exact ⟨(packedMask_eq _ _).mp same, List.append_cancel_left h⟩
  intro f g h
  have eq := (framed_prefix pref ((List.finRange n).map f) ((List.finRange n).map g)
    (by simp) (by simp) [] [] (by simpa [relationBits] using h)).1
  funext i
  exact List.map_eq_map_iff.mp eq i (List.mem_finRange i)

#print axioms relation_injective
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem relation_length {n : ℕ} (f : Fin n → Finset (Fin n)) :
    (relationBits f).length = n*(1+n)+1 := by
  have h (xs : List (Finset (Fin n))) : (framed packedMask xs).length = xs.length*(1+n)+1 := by
    induction xs with
    | nil => simp [framed]
    | cons x xs ih =>
      have len : (packedMask x).length = n := by simp [packedMask]
      simp only [framed,List.length_cons,List.length_append,len,ih,Nat.succ_mul xs.length]
      omega
  simp [relationBits,h]

#print axioms relation_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def graphInput {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Four Tape :=
  (List.replicate n true,relationBits G.pos,relationBits G.neg,List.replicate r true)

theorem graphInput_injective {n : ℕ} {G H : SignedGraph (Fin n)} {r s : ℕ}
    (h : graphInput G r = graphInput H s) : G = H ∧ r = s := by
  have p := relation_injective (congrArg (fun z => z.2.1) h : relationBits G.pos = relationBits H.pos)
  have q := relation_injective (congrArg (fun z => z.2.2.1) h : relationBits G.neg = relationBits H.neg)
  have z := congrArg (fun t => t.2.2.2.length) h
  refine ⟨?_,by simpa [graphInput] using z⟩
  cases G
  cases H
  simp_all

#print axioms graphInput_injective
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- The output is the ordered list of one-hot label rows. -/
def labelBits {n : ℕ} (f : Fin n → Fin n) := relationBits (fun i => {f i})

theorem labelBits_injective {n : ℕ} : Function.Injective (labelBits (n := n)) := by
  intro f g h
  have eq : (fun i => ({f i} : Finset (Fin n))) = (fun i => {g i}) := relation_injective h
  funext i
  simpa using congrFun eq i

#print axioms labelBits_injective
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
