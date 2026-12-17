import CorrelationClustering.AstraDeviceDistributeRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_layout (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (cs : List (Fin n)) (a z v : Tape) :
    gatherFeed (rowArgs ps U tab) (fun _ => true) cs a z v =
      (centreStack (commonPool tab) cs a,[false],
        copiedStreams (passStream (ps.map passPrefix)) cs.length z,
        repeatedMask false (packedMask U) cs.length v) := by
  induction cs generalizing a z v with
  | nil => rfl
  | cons c cs ih =>
    rw [gatherFeed,ih]
    rfl

#print axioms shared_layout
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def spreadTable := seqTable distribute repeatTable (fun _ => RepeatPC.again)
def shareTable := seqTable broadcastTable spreadTable (fun _ => Sum.inl DistributePC.load)

def shareCost (n w t s : ℕ) :=
  broadcastCost n w t+1+(distributeCost s n+1+(n*(4*n+3)+(n+2)))

/-- Supply only one child pool, one ordered pass stream and one mask. -/
def sharedInput (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) : Four Tape :=
  (unary n,(commonPool tab).reverse,unary (labelWidth n),
    protect (passStream (ps.map passPrefix)).reverse (packedMask U))

def sharedCost (ps : List (GridPass n)) (tab : RetainTable n) :=
  shareCost n (labelWidth n) (commonPool tab).length (passStream (ps.map passPrefix)).length

theorem shared_run (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) :
    Stops shareTable (.inl (.inl .start),sharedInput ps U tab)
      (.inr (.inr .done),gridFeed (rowArgs ps U tab)) (sharedCost ps tab) := by
  let s := passStream (ps.map passPrefix)
  let t := commonPool tab
  let a := centreStack t (List.finRange n) []
  let x := packedMask U
  have h := broadcast_run n t (protect s.reverse x)
  have g := seq_stops (q := repeatTable) (fun _ => RepeatPC.again)
    (distribute_run s a x) (distribute_mask x a (copiedStreams s x.length []))
  rw [show x.length = n by simp [x,packedMask]] at g
  unfold gridFeed
  rw [shared_layout,List.length_finRange]
  exact seq_stops (q := spreadTable) (fun _ => Sum.inl DistributePC.load) h g

#print axioms shared_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def sharedGrid := seqTable shareTable buildGrid (fun _ => Sum.inr GatherPC.next)

def SharedTrace (s : Four Tape) (v : Fin n → List (Mark (Fin n))) (i : ℕ) :=
  Stops sharedGrid (.inl (.inl (.inl .start)),s)
    (.inr (.inr .next),[],gridTape v,[],[]) i

theorem shared_grid (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (v : Fin n → List (Mark (Fin n))) (i : ℕ)
    (h : RowGrid (rowArgs ps U tab) v i) :
    SharedTrace (sharedInput ps U tab) v (sharedCost ps tab+1+i) := by
  exact seq_stops (q := buildGrid) (fun _ => Sum.inr GatherPC.next) (shared_run ps U tab) h

#print axioms shared_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
