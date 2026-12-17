import CorrelationClustering.AstraDeviceRecordHeader

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

def recordStream (z : Tape) :=
  blocksFeed (passBlocks ps) (false::blocksFeed (childBlocks tab) (false::protect (packedMask U) z))

def craftPair := seqTable craft craft (fun _ => CraftPC.start)
def pairTime := craftTime (passBlocks ps) (passTail n)+1+craftTime (childBlocks tab) (idTail n)

theorem record_pair (hn : 0 < n) (fb : identityDefaults tab) (t z v : Tape) :
    Stops craftPair (.inl .start,[],templateInput n t,recordStream ps U tab z,v)
      (.inr .done,childRecords tab (passRecords ps),t,protect (packedMask U) z,v)
      (pairTime ps tab) := by
  let s := protect (packedMask U) z
  have g := craft_run (passBlocks ps) (passTail n) [] (protect (idTail n).reverse t)
    (blocksFeed (childBlocks tab) (false::s)) v
  have h := craft_run (childBlocks tab) (idTail n) (passRecords ps) t s v
  rw [craft_passes] at g
  rw [craft_children hn tab fb] at h
  exact seq_stops (q := craft) (fun _ => CraftPC.start) g h

#print axioms record_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

def craftSource := seqTable craftPair wrapHeader (fun _ => WrapPC.start)
def buildRecords := seqTable buildTails craftSource (fun _ => Sum.inl (Sum.inl CraftPC.start))
def recordTime (z : Tape) :=
  tailsTime n (recordStream ps U tab z)+1+(pairTime ps tab+1+(3*n+2*labelWidth n+3))

/-- The input rows have no appended default entries. The counter, address
writer and two batch passes construct the exact record tape for stagedGrid. -/
theorem record_build (hn : 0 < n) (fb : identityDefaults tab) (t z v : Tape) :
    Stops buildRecords (.inl (.inl (.inl .start)),unary n,t,wordBits (n := n) none,
        protect (recordStream ps U tab z).reverse v)
      (.inr (.inr .done),sourceRecords ps U tab,t,z,v) (recordTime ps U tab z) := by
  have a := template_build hn (recordStream ps U tab z) t v
  have b := record_pair ps U tab hn fb t z (unary (labelWidth n) ++ (false::v))
  have c := record_header U (childRecords tab (passRecords ps)) t z v
  have d := seq_stops (q := wrapHeader) (fun _ => WrapPC.start) b c
  exact seq_stops (q := craftSource) (fun _ => Sum.inl (Sum.inl CraftPC.start)) a d

#print axioms record_build
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem recursive_defaults {xs : List (Fin n)} (nd : xs.Nodup) (B k r : ℕ)
    (P : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    (retainExecute nd B k r P K Z w).1.val.fallback = id := by
  cases r <;> rfl

#print axioms recursive_defaults
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
