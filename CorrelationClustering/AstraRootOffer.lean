import CorrelationClustering.AstraSeedPay

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {n r : ℕ}

structure Offer (n r : ℕ) where
  B : ℕ
  read : Query (Fin n)
  paid : Budget read r (allowance n r 0)

def view (p : Offer n r) := (p.B, values p.read)
abbrev Response (n r : ℕ) := Option (Offer n r) × ℕ
def project (x : Response n r) : Attempt (Fin n) := (x.1.map view,x.2)

variable [DecidableEq (Fin n)]

theorem loaded_ok (cs : List (Col (Fin n))) (hc : cs = columns (List.finRange n) r)
    (p : Packet (List.finRange n) r) (k : ℕ) (hk : k = laneBits n r) :
    let t := (loadedTable cs p).1
    values (rootRead t k) = t.rat ∧ Budget (rootRead t k) r (allowance n r 0) := by
  subst cs k
  rw [(loadedTable_spec p).1]
  apply rootRead_spec
  · simpa only [List.length_finRange] using (Exec.prepare_spec (by simp : ∀ i : Fin n,
      i ∈ List.finRange n) p).1
  · simpa only [List.length_finRange] using prepare_raw p

def offer (r B : ℕ) (rs : List (Row (Fin n))) (cs : List (Col (Fin n)))
    (hc : cs = columns (List.finRange n) r) : Response n r :=
  let xs := List.finRange n
  let out := seedPacket xs r rs (recoveredKeys xs r cs hc) (recoveredKeys_eq cs hc)
  let t := loadedTable cs out.1
  let z := t.1.paidVerify out.2.1 rs
  have lane : out.2.1 = laneBits n r := by
    simp only [out,seedPacket,Bits.laneCode_eq,xs,List.length_finRange]
  let a : Offer n r := ⟨B,rootRead t.1 out.2.1,(loaded_ok cs hc out.1 _ lane).2⟩
  (if z.1 then some a else none,out.2.2+(t.2+z.2))

theorem offer_spec (r B : ℕ) (rs : List (Row (Fin n))) (cs : List (Col (Fin n)))
    (hc : cs = columns (List.finRange n) r) :
    project (offer r B rs cs hc) = loadedTrial (List.finRange n) r B rs cs hc := by
  let xs := List.finRange n
  let out := loadedPacket xs r rs (recoveredKeys xs r cs hc) (recoveredKeys_eq cs hc)
  have lane : out.2.1 = laneBits n r := by
    simp only [out,loadedPacket,Bits.laneCode_eq,xs,List.length_finRange]
  have eq := (loaded_ok cs hc out.1 _ lane).1
  unfold out xs at eq
  simp only [project,offer,seedPacket_eq (by simp : ∀ i : Fin n, i ∈ List.finRange n),loadedTrial]
  split <;> simp only [Option.map_none,Option.map_some,view,eq]

#print axioms offer_spec
end CorrelationClustering.Astra.Exec.Mix
