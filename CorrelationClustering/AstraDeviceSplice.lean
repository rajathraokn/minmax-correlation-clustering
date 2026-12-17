import CorrelationClustering.AstraDeviceSiblingSingle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive SplicePC where
  | start | scan | bit | tag | done
  deriving Fintype, DecidableEq

def splice : Table SplicePC
  | .start,_ => some (.scan,.pop,.stay,.pop,.pop)
  | .scan,(_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit,(_,some b,_,_) => some (.tag,.stay,.pop,.stay,.push b)
  | .tag,_ => some (.scan,.stay,.stay,.stay,.push true)
  | .scan,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

theorem splice_scan (x y a t z v : Tape) :
    drive splice (3*x.length+1) (.scan,a,protect x t,z,protect y v) =
      some (.done,a,t,z,protect (x.reverse ++ y) v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem splice_run (x y a t z v : Tape) :
    Stops splice (.start,false::a,protect x t,false::z,false::protect y.reverse v)
      (.done,a,t,z,protect (y ++ x).reverse v) (3*x.length+2) := by
  rw [List.reverse_append]
  exact ⟨splice_scan x y.reverse a t z v,rfl⟩

def childBuffer (U : Finset (Fin n)) (z : Tape) := false::protect (packedMask U) z

theorem splice_stream (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (z : Tape) :
    passRaw ps ++ siblingAcc (childBuffer U z) tab = recordStream ps U tab z := by
  rw [passRaw,← child_feed_append]
  rfl

def spliceTail (ps : List (GridPass n)) (t v : Tape) : Four Tape :=
  (unary n,t,wordBits (n := n) none,protect (passRaw ps).reverse v)

def spliceMachine {Q : Type} [Fintype Q] (p : Table Q) :=
  seqTable (guardTable p) splice (fun _ => .start)

theorem splice_machine {Q : Type} [Fintype Q] {p : Table Q} {entry final : Q}
    {input : Four Tape} {i : ℕ} (ps : List (GridPass n)) (U : Finset (Fin n))
    (tab : RetainTable n) (t z v : Tape)
    (h : Stops p (entry,input) (final,[],siblingAcc (childBuffer U z) tab,[],[]) i) :
    Stops (spliceMachine p) (.inl (.start entry),zip4 protect input (spliceTail ps t v))
      (.inr .done,unary n,t,wordBits (n := n) none,protect (recordStream ps U tab z).reverse v)
      (5*i+2+1+(3*(siblingAcc (childBuffer U z) tab).length+2)) := by
  have g := splice_run (siblingAcc (childBuffer U z) tab) (passRaw ps) (unary n) t
    (wordBits (n := n) none) v
  rw [splice_stream] at g
  exact seq_stops (q := splice) (fun _ => .start) (boxed_stops (spliceTail ps t v) h) g

def recordsAfter {Q : Type} [Fintype Q] (p : Table Q) :=
  seqTable (spliceMachine p) buildRecords (fun _ => .inl (.inl (.inl .start)))

theorem records_after {Q : Type} [Fintype Q] {p : Table Q} {entry final : Q}
    {input : Four Tape} {i : ℕ} (hn : 0 < n) (ps : List (GridPass n)) (U : Finset (Fin n))
    (tab : RetainTable n) (fb : identityDefaults tab) (t z v : Tape)
    (h : Stops p (entry,input) (final,[],siblingAcc (childBuffer U z) tab,[],[]) i) :
    Stops (recordsAfter p) (.inl (.inl (.start entry)),zip4 protect input (spliceTail ps t v))
      (.inr (.inr (.inr .done)),sourceRecords ps U tab,t,z,v)
      (5*i+2+1+(3*(siblingAcc (childBuffer U z) tab).length+2)+1+recordTime ps U tab z) := by
  exact seq_stops (q := buildRecords) (fun _ => .inl (.inl (.inl .start)))
    (splice_machine ps U tab t z v h) (record_build ps U tab hn fb t z v)

#print axioms splice_scan
#print axioms splice_run
#print axioms splice_stream
#print axioms splice_machine
#print axioms records_after
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
