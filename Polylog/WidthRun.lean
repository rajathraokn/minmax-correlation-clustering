import Polylog.LabelRun

/-! Use the last ledger as a componentwise upper bound for every earlier ledger. The two columns have different bounds but the same number of entries. -/

namespace Polylog.Exact.LabelBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node bagBound)
open SizeBits (packLimit pairLimit pair_size pack_size)
open Fund.Replay (RequestJob Answer)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
def bookLimit (n : ℕ) := pairLimit (bagBound n (2*n)) (bagBound n (8*n*(2*n+1)))

def envelope (n t m : ℕ) :=
  packLimit (pairLimit t m) (bagBound n n) (bookLimit n) +
  pairLimit (bagBound n n) (bookLimit n) + Replay.ticks n

variable {V : Type} [LinearOrder V] (G : Graph V) (b : ℕ)

def Capped (cap : Ledger V) :=
  let A := chooseScale G.verts.card b
  ∀ v ∈ G.verts, cap.entries v ≤ A.L ∧ cap.payments v ≤ A.R * (A.L+1)

variable {G b} {cap s : Ledger V}

theorem book_size (pos : 0 < G.verts.card) (hb : 0 < b) (last : Capped G b cap)
    (le : Tally.Below s cap) : (book G s).length ≤ bookLimit G.verts.card := by
  let A := chooseScale G.verts.card b
  have l : A.L ≤ 2*G.verts.card := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have r : A.R ≤ 8*G.verts.card := (choose_valid pos hb).reserve.trans (by change 4*A.L ≤ 8*G.verts.card; omega)
  exact pair_size
    (vector_length G s.entries (fun v hv => (le v).1.trans ((last v hv).1.trans l)))
    (vector_length G s.payments (fun v hv => (le v).2.trans
      ((last v hv).2.trans (Nat.mul_le_mul r (Nat.succ_le_succ l)))))
end

/-! Each job uses the original descriptor encoding. Its reachable domain and the final values of both counters suffice to bound both directions of the exchange. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

noncomputable def legal (cap : Ledger V) :=
  Replay.proper (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
    (Store.root G b k x) cap

noncomputable def localSolver :=
  Replay.solveJob (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)

def allowance :=
  envelope G.verts.card (Nat.size (Frame.first (chooseScale G.verts.card b)).k)
    (ExtentBits.size G b L)

variable {G b k L x} {cap : Ledger V}

theorem width (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (budget : k ≤ Units.hi G) (query : Compute.query G b k L = some x)
    (last : Capped G b cap) {N : ℕ} (allowed : allowance G b L ≤ N) :
    ReplyBits.Width (job G b k L x) (answer G) (legal G b k L x cap) N := by
  intro j a h
  have depth : j.work.n ≤ (Store.root G b k x).k :=
    (Nat.le_add_left _ _).trans_eq h.2.1
  have task := ExtentBits.job_size good full budget query j.work h.1 depth
  have domain := FlatNet.domain_size (show Fintype.card V ≤ G.verts.card by
      rw [full,Finset.card_univ]) j.domain
  have input := pack_size task domain
    (book_size good.size good.positive last (Replay.initial_below h))
  have output := pair_size
    (vector_length G a.1 (b := G.verts.card) (fun v _ => Replay.labels_le h v))
    (book_size good.size good.positive last h.2.2.2.2.1)
  exact ⟨input.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans allowed)),
    output.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans allowed))⟩
end

/-! One polynomial counter on the original input serves for the time and space estimates. Its coefficients depend only on the accuracy parameter. -/

section
open RoomBits

theorem fits (b : ℕ) (hb : 0 < b) :
    RoomBits.Fits (fun d : Layout b => envelope d.n (Nat.size (Frame.first (params d)).k)
      (extent d)) := by
  have a := Fits.descriptor hb
  have n : RoomBits.Fits (fun d : Layout b => Nat.size (Frame.first (params d)).k) :=
    Fits.initial.smaller (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)
  unfold envelope bookLimit packLimit pairLimit bagBound Replay.ticks
  close_layout

theorem polynomial (b : ℕ) (hb : 0 < b) :
    ∃ p : Polynomial ℕ,
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V}, G.verts = Finset.univ → Compute.Good G b k L →
        allowance G b L ≤ p.eval (graph node G).length := by
  obtain ⟨p,hp⟩ := fits b hb
  refine ⟨p,?_⟩
  intro V ord ft G rel k L full good
  let d : Layout b :=
    ⟨G.verts.card,(graph node G).length,L.length,good.size,LevelBits.graph_vertices node G,
      good.length_lt.le⟩
  have n : Fintype.card V = G.verts.card := by rw [full,Finset.card_univ]
  unfold allowance ExtentBits.size
  rw [n]
  exact hp d

theorem time_le {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)
    [DecidableRel G.hard] (b : ℕ) (L : EventLog V) :
    Replay.ticks G.verts.card ≤ allowance G b L :=
  Nat.le_add_left _ _
end

end Polylog.Exact.LabelBits
