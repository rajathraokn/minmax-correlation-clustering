import CorrelationClustering.AstraDeviceChildPool

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def poolRead := seqTable seekChild (guardTable readRow) (fun _ => Guard.start ReadPhase.find)

def poolCap (n m l : ℕ) :=
  m*(2*childSpan n)+2*l+2+1+(5*childReadCap n+2)

/-- The mask and centre are on the first stack. Search the child list
and run the existing row reader on the matching block. The third stack
keeps the parent word, even on a miss. -/
theorem pool_run (c : Fin n) (tab : RetainTable n) (key z : Tape) :
    let x := wordBits (some c)
    let y := wordBits (some (childAnswer c (childSelect key tab)))
    ∃ k ≤ poolCap n tab.length key.length, ∃ t,
      Stops poolRead (.inl .seek,protect key (protect x []),childPool c tab,z,[])
        (.inr (.done .done),protect y.reverse [],t,false::z,[false]) k := by
  intro x y
  let s := childSelect key tab
  obtain ⟨i,bi,v,h⟩ := pool_seek c tab key (protect x []) z
  obtain ⟨j,bj,g⟩ := child_read c s
  have r := boxed_stops ([],v,z,[]) g
  have run := seq_stops (q := guardTable readRow) (fun _ => Guard.start ReadPhase.find) h r
  refine ⟨_,?_,protect (selectedRows c s) v,run⟩
  unfold poolCap
  omega

#print axioms pool_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pool_answer (c : Fin n) (tab : RetainTable n) (len : tab.length ≤ n)
    (key : Tape) (f : Bool) (skip : f = false → key = []) :
    childAnswer c (childSelect key tab) =
      if f then (packedProbe c key n (packedTable tab)).1 else c := by
  cases f with
  | false => rw [skip rfl,child_empty]; rfl
  | true => exact (child_select key c tab n len).symm

#print axioms pool_answer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev CleanPC := Sum QueryPC WashPC
abbrev PoolPC := Sum (Guard CleanPC) Bool

def openPool : Table Bool
  | false, _ => some (true,.stay,.pop,.stay,.pop)
  | true, _ => none

def keepPool := seqTable (guardTable cleanEntry) openPool (fun _ => false)
def entryChild := seqTable keepPool poolRead (fun _ => Sum.inl SeekPC.seek)

def poolTail (c : Fin n) (tab : RetainTable n) : Four Tape :=
  (protect (wordBits (some c)) [],childPool c tab,[],[])

def fullInput (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :=
  let t := rowInput id none p.1.val.rows []
  liftCfg (fun q => Sum.inl (β := Sum SeekPC (Guard ReadPhase)) (Sum.inl (β := Bool) q))
    (boxed (poolTail c tab) (liftCfg (Sum.inl (β := WashPC)) (queryInput c t p.2 U)))

theorem pool_entry (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (len : tab.length ≤ n) {k : ℕ} (h : CleanTrace U p c k) :
    let result := (retainEntry (List.finRange n) U p tab c).1
    ∃ i ≤ 5*k+5+poolCap n tab.length (3*(n+2)^2+4*k), ∃ t,
      Stops entryChild (fullInput p U c tab)
        (.inr (.inr (.done .done)),protect (wordBits (some result.2)).reverse [],t,
          false::protect (wordBits result.1) [],[false]) i := by
  intro result
  obtain ⟨label,f,key,run,skip,eq⟩ := h
  have size := drive_space run.1
  have keySize : key.length ≤ 3*(n+2)^2+4*k := by
    have cap := query_space p U c 0 (queryInput c (rowInput id none p.1.val.rows []) p.2 U) rfl
    simp only [tapeSize,liftCfg,List.length_nil] at size cap
    omega
  have first := boxed_stops (poolTail c tab) run
  let z := protect (wordBits label) []
  let w := protect key (protect (wordBits (some c)) [])
  have op : Stops openPool (false,w,false::childPool c tab,z,[false])
      (true,w,childPool c tab,z,[]) 1 := ⟨rfl,rfl⟩
  have a := seq_stops (q := openPool) (fun _ => false) first op
  obtain ⟨j,b,t,g⟩ := pool_run c tab key z
  have full := seq_stops (q := poolRead) (fun _ => Sum.inl SeekPC.seek) a g
  have answer : (label,childAnswer c (childSelect key tab)) = result := by
    rw [pool_answer c tab len key f skip]
    exact eq tab
  rw [← answer]
  refine ⟨_,?_,t,full⟩
  unfold poolCap at *
  omega

#print axioms pool_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
