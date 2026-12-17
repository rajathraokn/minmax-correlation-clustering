import CorrelationClustering.AstraDeviceChildData

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def selectedRows (c : Fin n) : Option (Fitted n (Fin n)) → Tape
  | none => rowInput some c [] []
  | some s => childData s

def childReadCap (n : ℕ) := (2*n+1)*(4*labelWidth n+4)+1

theorem child_read (c : Fin n) (s : Option (Fitted n (Fin n))) :
    let t := selectedRows c s
    let x := wordBits (some c)
    let y := wordBits (some (childAnswer c s))
    ∃ k ≤ childReadCap n, Stops readRow (.find,x,t,[],[]) (.done,y.reverse,t,[],[]) k := by
  cases s with
  | none =>
    obtain ⟨k,b,h⟩ := read_rows some c c [] [] []
    refine ⟨k,b.trans ?_,h⟩
    simp only [childReadCap,List.length_nil,Nat.add_zero]
    gcongr
    omega
  | some s =>
    have pos : 0 < n := Nat.zero_lt_of_lt c.isLt
    obtain ⟨k,b,h⟩ := read_rows some (⟨0,pos⟩ : Fin n) c (closedRows s) [] []
    rw [child_fetch] at h
    simp only [selectedRows,childData,dif_pos pos]
    refine ⟨k,b.trans ?_,h⟩
    simp only [childReadCap,List.length_nil,Nat.add_zero]
    have len := (closedRows_bound s).1
    gcongr

#print axioms child_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Use a length-delimited representation for skipping blocks. The only
centre-dependent part is the default row tape at the end of the list. -/
def childPool (c : Fin n) : RetainTable n → Tape
  | [] => false :: protect (selectedRows c none) []
  | (P,a)::tab => true :: protect (packedMask P) (protect (childData a.1) (childPool c tab))

def childSpan (n : ℕ) := 2*n+2*(packedWidth n + labelWidth n)+3

theorem pool_length (c : Fin n) (tab : RetainTable n) :
    (childPool c tab).length ≤ tab.length*childSpan n + 2*labelWidth n+5 := by
  induction tab with
  | nil => simp [childPool,protect_length,selectedRows,rowInput,framed,wordBits,field_length]; omega
  | cons p tab ih =>
    obtain ⟨P,a⟩ := p
    have le := child_data a.1
    simp only [childPool,List.length_cons,protect_length,packedMask,List.length_map,
      List.length_finRange,Nat.succ_mul]
    unfold childSpan at *
    omega

#print axioms pool_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pool_seek (c : Fin n) (tab : RetainTable n) (key a z : Tape) :
    let t := selectedRows c (childSelect key tab)
    ∃ k ≤ tab.length*(2*childSpan n) + 2*key.length+2, ∃ rest,
      Stops seekChild (.seek,protect key a,childPool c tab,z,[])
        (.ready,a,protect t rest,false::z,[false]) k := by
  induction tab with
  | nil =>
    refine ⟨(2*key.length+1)+1,by simp,[],?_,rfl⟩
    exact (child_ready key a (protect (selectedRows c none) []) z).1
  | cons p tab ih =>
    obtain ⟨P,b⟩ := p
    let data := childData b.1
    let rest := childPool c tab
    obtain ⟨i,bi,h⟩ := child_record key (packedMask P) a (protect data rest) z
    rw [show (packedMask P).length = n by simp [packedMask]] at bi
    have bound : data.length ≤ packedWidth n + labelWidth n := child_data _
    rw [List.length_cons,Nat.succ_mul,childSelect,childPool]
    by_cases hit : key = packedMask P
    · rw [if_pos hit] at h ⊢
      refine ⟨_,?_,rest,stops_after h (child_ready key a (protect data rest) z)⟩
      unfold childSpan
      omega
    · rw [if_neg hit] at h ⊢
      obtain ⟨j,bj,w,g⟩ := ih
      refine ⟨_,?_,w,stops_after h (stops_after (child_skip (protect key a) data rest z) g)⟩
      unfold childSpan at *
      omega

#print axioms pool_seek
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
