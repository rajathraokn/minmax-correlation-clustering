import Polylog
open Polylog Finset

-- Thresholds at both ends, gaps, no queries, simultaneous hits.
private def sample : Windows ℕ ℕ where
  y _ v := v
  start _ j := 2+6*j
  width := 1
  count := 4
  pos := by norm_num
  space := by
    intro i j k lt _
    have h : (j:ℚ)+1 ≤ k := by exact_mod_cast lt
    linarith

#guard sample.rank 0 1 == 0
#guard sample.rank 0 2 == 1
#guard sample.rank 0 7 == 1
#guard sample.rank 0 8 == 2
#guard sample.member [(0,0)] 2 (0,0)
#guard !sample.member [(0,0)] 5 (0,0)
#guard !sample.member [(0,0)] 7 (0,0)
#guard sample.peel [] (fun _ x => x) 19
#guard ([(0,0),(1,0)].filter (sample.member [(0,0),(1,0)] 2)).length == 2
#guard sample.peel [(0,0)] (fun _ x => x) 3
#guard !sample.peel [(0,0)] (fun _ x => x) 4
#guard Hinge.excess (range 7) 1 (fun i => (i:ℚ)) == 10
#guard Hinge.excess (∅ : Finset ℕ) 1 (fun _ => 99) == 0
#guard Hinge.slack (Hinge.active (range 7) 1 (fun i => i)) 1 (fun i => i) 9 == -1
#guard chooseRanks (range 2) 8 0 (fun (_ : ℕ) v => v) [0,1] (fun _ => 1)
  (fun _ => 2) == [(0,1),(1,1)]
#guard Graph.level 1 == 1
#guard Graph.level 9 == 5

#print axioms Polylog.Windows.plan_spec
#print axioms Polylog.Windows.peel_crossing
#print axioms Polylog.Motion.witnesses
#print axioms Polylog.Motion.sparse
#print axioms Polylog.Grid.movement
#print axioms Polylog.Grid.Trials.learn
#print axioms Polylog.Labels.lift
#print axioms Polylog.Hinge.feasible
#print axioms Polylog.Hinge.old_margin
#print axioms Polylog.Hinge.fixed_mass
#print axioms Polylog.Hinge.marks
#print axioms Polylog.Work.Cert.bound
#print axioms Polylog.Work.child
#print axioms Polylog.Old.calls
#print axioms Polylog.Graph.certified
#print axioms Polylog.Shared.old_trial
#print axioms Polylog.Shared.few
#print axioms Polylog.Shared.query
#print axioms Polylog.Shared.Query.gap
#print axioms Polylog.Shared.retain_homogeneous
#print axioms Polylog.Shared.retain_valid
#print axioms Polylog.Shared.reuse
#print axioms Polylog.Shared.root_valid
#print axioms Polylog.Shared.Built.midpoint
#print axioms Polylog.Shared.safe_reject
#print axioms Polylog.Shared.root_midpoint
#guard Shared.fee 1 2 4 == 1
#guard Shared.fee 1 3 10 == 0
#guard Shared.fee 1 0 3 == 0

-- The tester may accept, then reject at a larger value below OPT.
private def tester (k : ℕ) := if k = 1 ∨ 5 ≤ k then some k else none
#guard Budget.search tester 4 0 9 9 == (5,5)
#guard Budget.search (fun k => some k) 5 0 14 14 == (0,0)
#guard Budget.search tester 0 1 1 1 == (1,1)
#print axioms Polylog.Budget.solve
#print axioms Polylog.Budget.compete

-- A failed first trial advances from a large ball to a sparse level.
private def caps (i : ℕ) := if i = 0 then 8192 else if i = 1 then 2048 else 0
#guard Radius.pick caps 300 1 == 0
#guard Radius.pick caps 1 1 == 1
#guard Radius.scan caps (fun j => if j = 0 then 300 else 1) 1 1 0 == 1
#guard Radius.scan caps (fun _ => 350) 1 1 0 == 0
#guard Radius.cap 12 3 2 0 == 512
#guard Radius.cap 12 3 2 2 == 1
#guard Radius.cap 12 3 2 3 == 0
#print axioms Polylog.Radius.select
#print axioms Polylog.Radius.shrink
#print axioms Polylog.Radius.path
#print axioms Polylog.Radius.ends
#print axioms Polylog.Radius.consume
#print axioms Polylog.Shared.stable_row
#print axioms Polylog.Shared.progress
#print axioms Polylog.Shared.unmarked

#guard Anchor.greedyPack (fun a b : ℕ => ((max a b - min a b : ℕ) : ℚ))
  1 (· != 4) [0,1,2,3,4,5,7] == [7,5,2,0]
#guard Padded.heavy (range 1) (fun _ => 3) 0 1 4 1 2 == {0,1}
#print axioms Polylog.Anchor.greedyPack_cover
#print axioms Polylog.Anchor.greedyPack_sep
#print axioms Polylog.Anchor.greedyPack_members
#print axioms Polylog.Anchor.ball_stable
#print axioms Polylog.Padded.heavy_bound
#print axioms Polylog.Ledger.post_ok
#print axioms Polylog.Ledger.total_calls

#print axioms Polylog.Windows.Split.close_kept
#print axioms Polylog.Windows.Split.remote
#print axioms Polylog.Windows.Split.within
#print axioms Polylog.Windows.Split.crossing

#guard (Rounds.run (fun (_ : Finset ℕ) (s : ℕ) => (fun x => decide (x = s), s+1)) 3 (range 3) 0).2 == 3
#guard Anchor.centers (range 4) (fun u v => if u = v then 0 else 1) 0 1 [0,1,1,2,3] == range 4
#print axioms Polylog.Windows.Split.detailed
#print axioms Polylog.Windows.Pivot.ready
#print axioms Polylog.Windows.Pivot.strict
#print axioms Polylog.Windows.Pivot.is_child
#print axioms Polylog.Windows.Pivot.perform
#print axioms Polylog.Anchor.count
#print axioms Polylog.Anchor.coverage
#print axioms Polylog.Anchor.Scene.Valid.assign
#print axioms Polylog.Anchor.Scene.Valid.registered
#print axioms Polylog.Anchor.Scene.Valid.opponent
#print axioms Polylog.Anchor.Scene.Family.Prepared.geometry
#print axioms Polylog.Anchor.Scene.Family.Prepared.signals
#print axioms Polylog.Padded.Bank.capacity
#print axioms Polylog.Padded.Bank.layout
#print axioms Polylog.Padded.Bank.room
#print axioms Polylog.Anchor.Scene.Family.execute
#print axioms Polylog.Motion.epochs
#print axioms Polylog.Motion.observations
#print axioms Polylog.Rounds.run_spec
#print axioms Polylog.Rounds.partition

#guard Quota.threshold 0 == 1
#guard Quota.threshold 16 == 1
#guard Quota.threshold 17 == 2
#guard (Motion.marked (range 3) (range 2) (fun t x => if t = x.1 then 1 else 0) 1 1 1) == range 2
#print axioms Polylog.Motion.marked_bound
#print axioms Polylog.Motion.marked_grows
#print axioms Polylog.Motion.slice
#print axioms Polylog.Quota.parameters
#print axioms Polylog.Quota.capacity
#print axioms Polylog.Quota.shared
#print axioms Polylog.Motion.Segment.close
#print axioms Polylog.Anchor.observed_valid

#guard Fund.rep [2,1,0] (range 3) (fun u => u%2) 0 == 2
#guard Fund.rep [2,1,0] (range 2) (fun u => u%2) 0 == 0
#guard Fund.requests (Fund.oldCost 3 (fun _ => range 2)) [0,1,2] 1 == 7
#guard Fund.requests (Fund.oldCost 3 (fun _ => range 2)) [0,1,2] 2 == 0
#guard Fund.invoice (range 3) (fun _ _ => 1) (range 4) (fun i _ _ => i) 1 2 == 7
#guard Fund.invoice (range 3) (fun _ _ => 1) (range 4) (fun i _ _ => i) 1 3 == 0
#print axioms Polylog.Fund.Good.total
#print axioms Polylog.Fund.Bill.insert
#print axioms Polylog.Fund.Bundle.valid
#print axioms Polylog.Fund.Partition.representatives
#print axioms Polylog.Fund.batch_spec
#print axioms Polylog.Fund.exact_fees
#print axioms Polylog.Fund.deposit
#print axioms Polylog.Fund.release
#print axioms Polylog.Fund.loop_spec
#print axioms Polylog.Fund.deal_spec
#print axioms Polylog.Fund.play_spec
#print axioms Polylog.Fund.geometric
#print axioms Polylog.Fund.Plan.compare
#print axioms Polylog.Fund.allocation
#print axioms Polylog.Fund.Plan.Scaled.old
#print axioms Polylog.Fund.Plan.Scaled.radial
#print axioms Polylog.Fund.Plan.price_test
#print axioms Polylog.Fund.Record.verify
#print axioms Polylog.Fund.Record.Available.source
#print axioms Polylog.Fund.Guided.plays
#print axioms Polylog.Fund.Program.sound
#print axioms Polylog.Fund.settlement
#print axioms Polylog.Fund.Success.bound
#print axioms Polylog.Fund.compete
-- Rational thirds, asymmetric weights and a diagonal penalty.
private def fractional (n : ℕ) : Graph ℕ where
  verts := range n
  pos := fun u v => if u = 0 ∧ v = 1 then 2/3 else 0
  neg := fun u v => if u = 1 ∧ v = 1 then 1/5 else 0
  hard _ _ := False
  pos_nn _ _ := by split <;> norm_num
  neg_nn _ _ := by split <;> norm_num

#guard Units.den (fractional 0) == 1
#guard Units.hi (fractional 0) == 0
#guard Units.den (fractional 2) == 15
#guard Units.hi (fractional 2) == 10
#guard Units.target (fractional 2) id == 10
#guard Units.target (fractional 2) (fun _ => 0) == 3
#guard Units.worst (fractional 2) id == (2:ℚ)/3
#guard Units.worst (fractional 2) (fun _ => 0) == (1:ℚ)/5
#print axioms Polylog.Units.exact_row
#print axioms Polylog.Units.load_le
#print axioms Polylog.Units.attained
#print axioms Polylog.Units.upper
#print axioms Polylog.Units.attained_minimum
#print axioms Polylog.Units.approximation

private def tiny : Anchor.Scene ℕ where
  Y₀ := range 2
  Y := range 2
  order := [1,0]
  exc := ∅
  d₀ x y := if x = y then 0 else 1
  d x y := if x = y then 0 else 1
  h := 1
  b := 1
  ρ := 1/2^25

private def smallSeries : Anchor.Series ℕ :=
  ⟨range 2,tiny.d,0,fun j => if j = 0 then 2 else 0,fun _ => tiny,[1,0]⟩

#guard smallSeries.select ∅ == none
#guard smallSeries.select (range 2) == some (0,1,1)
#guard smallSeries.select {0} == some (0,0,0)
#guard Anchor.opponents tiny 0 == [1]
#guard Anchor.opponents tiny 1 == [0]
#print axioms Polylog.Anchor.Series.Valid.choose
#print axioms Polylog.Anchor.Series.select_spec
#print axioms Polylog.Anchor.opponents_spec
#print axioms Polylog.Anchor.Table.Valid.capacity
#print axioms Polylog.Anchor.Table.Valid.stable
#print axioms Polylog.Anchor.Table.Valid.prepare
#print axioms Polylog.Anchor.Table.Valid.snapshot
#print axioms Polylog.Fund.Machine.Valid.depth_lt
#print axioms Polylog.Fund.Machine.Valid.bundle
#print axioms Polylog.Fund.Machine.Valid.dispatch
#print axioms Polylog.Fund.Machine.Valid.compile
#print axioms Polylog.Fund.Machine.Ready.success
#print axioms Polylog.Fund.Machine.Oracle.solver
#print axioms Polylog.Fund.Machine.approximation
#print axioms Polylog.Shared.Basic.restrict
#print axioms Polylog.Shared.Packet.Valid.built_transfer
#print axioms Polylog.Shared.Packet.Valid.transfer_iff
#print axioms Polylog.Shared.Packet.Valid.retry
#print axioms Polylog.Anchor.Scene.Valid.margin
#print axioms Polylog.Anchor.Scene.Valid.forced_restart
#print axioms Polylog.Anchor.Table.valid_packet
#print axioms Polylog.Anchor.Table.must_leave

#guard Motion.stamp 1 300 (1/3) 1 == 0
#guard Motion.stamp 1 300 (1/3) 2 == 1
#guard Motion.stamp 1 300 (2/3) 1 == 1
#guard Motion.stamp 1 1 0 1 == 100
#guard Motion.stamp (1/10) 100 1 1 == 11
#guard Grid.value (range 3) (fun i => (i:ℚ)/4) == 3/2
private def samples (i u v : ℕ) : ℚ := if u = v then 0 else (i:ℚ)/4
#guard Shared.envelope ∅ (1/4) samples 1 2 == 0
#guard Shared.envelope (range 4) (1/4) samples 1 1 == 0
#guard Shared.envelope (range 4) (1/4) samples 1 2 == (3:ℚ)/16
private def sampleTable : Anchor.Table ℕ :=
  ⟨0,0,2,2,1,1/12,by norm_num,by norm_num,tiny.d,tiny.d,fun _ _ => 0⟩
#guard (sampleTable.pairOrder tiny).length == 2
#guard (sampleTable.pairOrder {tiny with order := [1,1,0,1]}).length == 2
#guard (sampleTable.pairOrder {tiny with Y₀ := ∅, order := []}).length == 0
#print axioms Polylog.Grid.Opt.forward
#print axioms Polylog.Motion.same_stamp
#print axioms Polylog.Motion.stamp_count
#print axioms Polylog.Motion.Stream.Valid.trace
#print axioms Polylog.Motion.Trace.watch
#print axioms Polylog.Motion.Period.segment
#print axioms Polylog.Shared.envelope_basic
#print axioms Polylog.Shared.envelope_from_slack
#print axioms Polylog.Shared.Form.feasible_iff
#print axioms Polylog.Shared.Form.midpoint
#print axioms Polylog.Shared.Form.canonical
#print axioms Polylog.Shared.Form.Run.Valid.checked
#print axioms Polylog.Shared.Form.Run.Valid.rows
#print axioms Polylog.Anchor.Table.of_optimizers
#print axioms Polylog.Motion.RootRun.Valid.checked
#print axioms Polylog.Motion.RootRun.Valid.feed
#print axioms Polylog.Motion.Feed.window
#print axioms Polylog.Motion.Feed.old
#print axioms Polylog.Motion.Feed.scene
#print axioms Polylog.Anchor.Table.advance
#print axioms Polylog.Motion.retry_bound
#guard Motion.resolution 1 1 0 == 400000
#guard Motion.ceiling 1 1 0 0 == 1
#guard Work.limit 2 0 2 3 == 48
#guard Work.drive (fun i : ℕ => if i = 1 then Sum.inl i else Sum.inr (i+1)) 1 0 == none
#guard Work.drive (fun i : ℕ => if i = 1 then Sum.inl i else Sum.inr (i+1)) 2 0 == some 1
#print axioms Polylog.Anchor.Table.growing
#print axioms Polylog.Anchor.Table.window_grows
#print axioms Polylog.Anchor.Table.subset_current
#print axioms Polylog.Motion.grid_small
#print axioms Polylog.Motion.stamp_lt
#print axioms Polylog.Work.epoch_bound
#print axioms Polylog.Work.level_count
#print axioms Polylog.Work.Cache.Valid.bound
#print axioms Polylog.Work.Archive.Valid.bound
#print axioms Polylog.Work.Engine.Valid.done
#print axioms Polylog.Fund.Machine.prepared
#print axioms Polylog.Fund.Machine.sweep_approximation

private def eight : Work.Scale := ⟨8,2⟩
private def baseFrame := Work.Frame.first eight
#guard eight.J == 4
#guard eight.H == 16
#guard baseFrame.k == 128
#guard baseFrame.s eight 1 == 8
#guard baseFrame.s eight 2 == 0
#guard (baseFrame.old eight 0).k == 8
#guard (baseFrame.old eight 0).m == 3
#guard (baseFrame.window eight 0).M eight == 128
#guard (baseFrame.window eight 0).k == 8
#guard (Work.Route.frame eight [Work.Digit.old 0 42 17]).D eight == 1024
#guard (Work.Route.frame eight [Work.Digit.window 0 42 17 eight.P 0 0]).m == 4
#guard (Work.chooseScale 1 1).H == 2
#print axioms Polylog.Work.Scale.Valid.depth
#print axioms Polylog.Work.Scale.Valid.reserve
#print axioms Polylog.Work.Scale.Valid.large
#print axioms Polylog.Work.Frame.first_valid
#print axioms Polylog.Work.Frame.first_size
#print axioms Polylog.Work.Frame.Valid.next
#print axioms Polylog.Work.Frame.Valid.fresh
#print axioms Polylog.Work.Frame.Valid.last
#print axioms Polylog.Work.Frame.Valid.population
#print axioms Polylog.Work.Frame.Valid.decrease
#print axioms Polylog.Work.Frame.Valid.pairs
#print axioms Polylog.Work.Frame.index_lt
#print axioms Polylog.Work.Frame.index_strict
#print axioms Polylog.Work.Route.old
#print axioms Polylog.Work.Route.window
#print axioms Polylog.Work.Route.Closed.cache
#print axioms Polylog.Work.Journal.Valid.extend
#print axioms Polylog.Work.Journal.Valid.reject
#print axioms Polylog.Work.Journal.Valid.bounded
#print axioms Polylog.Work.sweep_bound
#print axioms Polylog.Work.radius_range
#print axioms Polylog.Work.width_range
#print axioms Polylog.Work.Frame.old_reading
#print axioms Polylog.Work.Frame.joint_reading
#print axioms Polylog.Work.Frame.pair_number

private def testRows : Shared.LP.Rows (Fin 2) :=
  Shared.LP.leRow ((Shared.LP.Aff.mass 0).add (Shared.LP.Aff.mass 0)) (Shared.LP.Aff.lit 3)
#guard (Shared.LP.columns testRows).card == 1
#guard Shared.LP.coefficient (.mass 0) (testRows[0]?.getD (Shared.LP.Aff.lit 0)).terms == 2
#guard (Shared.Net.empty (V := Fin 2)).size == 0
#guard ((Shared.Net.empty (V := Fin 2)).emit Finset.univ 0 1).length == 1
#print axioms Polylog.Shared.Built.net
#print axioms Polylog.Shared.Net.resize
#print axioms Polylog.Shared.Net.length
#print axioms Polylog.Shared.Net.flatten
#print axioms Polylog.Shared.LP.encode_iff
#print axioms Polylog.Shared.LP.root_compile
#print axioms Polylog.Shared.LP.agrees
#print axioms Polylog.Shared.LP.exact_feasible
#print axioms Polylog.Work.Journal.Interrupted.progress
#print axioms Polylog.Work.Driver.Valid.checked
#print axioms Polylog.Work.Driver.Valid.terminates
#print axioms Polylog.Fund.Machine.complete_inputs
#print axioms Polylog.Shared.LP.assemble
#print axioms Polylog.Shared.LP.header_read
#print axioms Polylog.Shared.LP.header_write
#print axioms Polylog.Shared.LP.Projects.nonempty
#print axioms Polylog.Shared.LP.joint_compile
#print axioms Polylog.Shared.LP.Model.sat_iff
#print axioms Polylog.Shared.LP.Model.represent
#print axioms Polylog.Shared.LP.Model.recover
#print axioms Polylog.Shared.LP.Model.feasibility
#print axioms Polylog.Shared.LP.minimum_of_matrix
#print axioms Polylog.Shared.LP.main_exact
#print axioms Polylog.Shared.LP.many_exact
#guard Shared.LP.slot 0 0 == 2
#guard Shared.LP.slot 1 1 == 5
private def ep : Shared.LP.Model (Fin 2) ℕ := ⟨[],fun _ => Shared.LP.Aff.lit 0,[0,1]⟩
#guard (ep.build 3).length == 8
#guard ep.price.terms.length == 2
#print axioms Polylog.Exact.endpoint
#print axioms Polylog.Exact.improve
#print axioms Polylog.Exact.dominates
#print axioms Polylog.Exact.solve_spec
#print axioms Polylog.Shared.LP.optimize_spec
#print axioms Polylog.Shared.LP.Model.correct
#print axioms Polylog.Shared.LP.Model.run_spec
#print axioms Polylog.Shared.LP.main_decision
#print axioms Polylog.Shared.LP.many_decision
#print axioms Polylog.Shared.LP.Model.build_size
#print axioms Polylog.Shared.LP.base_size
#print axioms Polylog.Shared.LP.edge_size
#print axioms Polylog.Shared.LP.net_bound
#print axioms Polylog.Shared.LP.main_bound
#print axioms Polylog.Shared.LP.many_bound
#print axioms Polylog.Shared.Net.splice_model
#print axioms Polylog.Shared.Net.splice_size
#print axioms Polylog.Shared.Net.splice_built
#print axioms Polylog.Shared.Net.splice_keep
#print axioms Polylog.Shared.Net.grow_built
open Polylog.Exact

-- Empty rows and a flat objective.
#guard ((solve ([] : List ℕ) [] (fun _ => 0)).map (fun x => x 0)) == some 0
-- A finite minimum even with no upper bound.
#guard ((solve [0] [(fun x => 7-3*x 0)] (fun x => x 0)).map (fun x => x 0)) == some (7/3)
-- A flat price on a half-line that excludes zero.
#guard ((solve [0] [(fun x => x 0+3)] (fun _ => 1)).map (fun x => x 0)) == some (-3)
-- Two inconsistent bounds.
#guard (solve [0] [(fun x => 4-x 0),(fun x => x 0-3)] (fun _ => 0)).isNone
-- Two coordinates, one joint inequality, a unique minimizer.
private def planeTest : List (Row ℕ) :=
  [(fun x => 3-x 0-x 1),(fun x => 1-x 0),(fun x => -x 1)]
#guard ((solve [0,1] planeTest (fun x => 2*x 0 + x 1)).map
  (fun x => (x 0,x 1))) == some (1,2)
-- A literal coordinate with three tangents.
private def trialLP : Polylog.Shared.LP.Model (Fin 1) ℕ :=
  ⟨[],fun _ => Polylog.Shared.LP.Aff.lit (1/2),[0]⟩
-- Keep the three-tangent test for the independent reference routine.
#guard (((Polylog.Shared.LP.optimize (trialLP.build 2) trialLP.price).map trialLP.output).map
  (fun p => (p.1 0,p.2 0))) == some (1/2,1/4)
-- Both endpoint tangents vanish at the midpoint. Exercise the full optimizer.
#guard ((trialLP.run 1).map (fun p => (p.1 0,p.2 0))) == some (1/2,0)

#print axioms Polylog.Fund.Blueprint.valid
#print axioms Polylog.Fund.Blueprint.Checked.compile
#print axioms Polylog.Fund.Blueprint.success
#print axioms Polylog.Exact.visit_length
#print axioms Polylog.Fund.Package.decide_root
#print axioms Polylog.Fund.Package.solver
#print axioms Polylog.Fund.Package.approximation
#guard (visit [0,1] planeTest).length == 16
#guard (visit [0,1,0] planeTest).length == 64
#guard (visit [0,1,2] ([] : List (Row ℕ))).length == 1
#print axioms Polylog.Shared.Net.install
#print axioms Polylog.Shared.Net.Step.trans
#print axioms Polylog.Shared.Net.Path.between
#print axioms Polylog.Shared.Net.Path.legal
#print axioms Polylog.Shared.LP.Decision.live
#print axioms Polylog.Shared.LP.root_history
#print axioms Polylog.Shared.LP.joint_history
#print axioms Polylog.Anchor.Table.repair_step
#print axioms Polylog.Anchor.Table.attempted
#print axioms Polylog.Anchor.Table.retry
#print axioms Polylog.Shared.LP.Short.support
#print axioms Polylog.Shared.LP.Model.short_matrix
#print axioms Polylog.Shared.LP.root_columns
#print axioms Polylog.Shared.LP.joint_columns
#print axioms Polylog.Height.numerator
#print axioms Polylog.Height.mul
#print axioms Polylog.Height.add
#print axioms Polylog.Height.sum_list
#print axioms Polylog.Shared.LP.matrix_height
#print axioms Polylog.Units.InputHeight.den_bound
#print axioms Polylog.Units.InputHeight.hi_bound
#print axioms Polylog.Units.InputHeight.budget
#print axioms Polylog.Motion.change_count
#print axioms Polylog.Motion.first_crossing
#print axioms Polylog.Motion.compressed_marks
#print axioms Polylog.Motion.compress_segment
#print axioms Polylog.Anchor.Table.same_exceptions
#print axioms Polylog.Anchor.Table.Valid.compact
#print axioms Polylog.Anchor.Table.Valid.compact_length
#print axioms Polylog.Motion.update_correct
#print axioms Polylog.Motion.online
open Polylog Finset
-- Simultaneous hits, returns to baseline, and a final new hit.
private def jumpsSample (i : ℕ) (p : ℕ × ℕ) : ℚ :=
  if (i = 1 ∧ p.1 < 2) ∨ (i = 3 ∧ p.1 = 2) then 1 else 0
#guard (Motion.flagsAndTimes (range 3) {0} 1 1 jumpsSample 0) == (∅,∅)
#guard (Motion.flagsAndTimes (range 3) {0} 1 1 jumpsSample 1) == ({0,1},{1})
#guard (Motion.flagsAndTimes (range 3) {0} 1 1 jumpsSample 2) == ({0,1},{1})
#guard (Motion.flagsAndTimes (range 3) {0} 1 1 jumpsSample 3) == (range 3,{1,3})
#guard (Motion.flagsAndTimes (range 3) {0} 1 1 jumpsSample 4) == (range 3,{1,3})
#guard (Motion.sampleAt (range 3) {0} jumpsSample 1 1 4 3) == 4
#guard (Motion.sampleAt (range 3) {0} jumpsSample 1 1 4 2) == 3
#guard (Motion.sampleAt (range 3) {0} jumpsSample 1 1 4 1) == 1
#guard (Motion.sampleAt (range 3) {0} jumpsSample 1 1 4 0) == 0
#guard (Motion.sampleAt (range 3) {0} jumpsSample 1 1 0 1) == 0
#guard ((Shared.LP.Aff.average 0 (range 2) (range 3)).width == 6)
#guard ((Shared.LP.Aff.average 0 (range 0) (range 3)).width == 0)
#print axioms Polylog.scan_success
#print axioms Polylog.scan_failed
#print axioms Polylog.Fund.Page.old_mem
#print axioms Polylog.Fund.Page.fresh_mem
#print axioms Polylog.Fund.Page.Matches.collect
#print axioms Polylog.Fund.Page.Matches.smaller
#print axioms Polylog.Fund.Reader.Valid.size_at
#print axioms Polylog.Fund.Reader.Valid.complete
#print axioms Polylog.Fund.Store.Local.checked
#print axioms Polylog.Fund.Store.package_valid
#print axioms Polylog.Fund.Store.pass_bound
#print axioms Polylog.Fund.Store.approximation
#print axioms Polylog.Fund.Schedule.Aligned.observed
#print axioms Polylog.Fund.Schedule.Aligned.series_ok
#print axioms Polylog.Fund.Schedule.Aligned.loaded
#print axioms Polylog.Fund.Samples.Sound.run_valid
#print axioms Polylog.Fund.Samples.Sound.frozen
#print axioms Polylog.Fund.Samples.Sound.install
#print axioms Polylog.Fund.Schedule.Source.Sound.page
#print axioms Polylog.Fund.Schedule.Source.Sound.failed
#print axioms Polylog.Work.Journal.register_adds
#print axioms Polylog.Work.Notice.interrupted
#print axioms Polylog.Fund.Provider.checked
#print axioms Polylog.Fund.Provider.approximation
open Polylog Finset
private def fetchTest (i : ℕ) : Except ℕ ℕ :=
  if i < 10 then .ok (i*i) else .error i
private def scanTest (l : List ℕ) (k : ℕ) : ℕ ⊕ ℕ :=
  match Polylog.scan 99 fetchTest l with
  | .error i => .inl i
  | .ok f => .inr (f k)
#guard scanTest [] 12 == .inr 99
#guard scanTest [1,3,1] 3 == .inr 9
#guard scanTest [1,3,1] 1 == .inr 1
#guard scanTest [0,2,7] 5 == .inr 99
#guard scanTest [2,17,14,0] 2 == .inl 17
#guard scanTest [9,10] 10 == .inl 10
private def tinyRequest (k : ℕ) (Y : Finset ℕ) : Fund.Request ℕ :=
  ⟨k,0,Y,fun u v => if u = v then 0 else 1,1/2⟩
#guard decide (tinyRequest 0 ∅).small
#guard decide (tinyRequest 1 {0}).small
#guard !decide (tinyRequest 2 {0,1}).small
private def sampleRoute : Work.Route := [⟨1,2,3,0⟩,⟨0,4,0,1⟩]
#guard (Work.Journal.start.register sampleRoute).routes.card == 3
#guard ((Work.Journal.start.register sampleRoute).register sampleRoute).routes.card == 3
#guard decide (sampleRoute.tail ∈ (Work.Journal.start.register sampleRoute).routes)

#print axioms Polylog.Motion.recent_spec
#print axioms Polylog.Motion.recent_same
#print axioms Polylog.Motion.recent_reset
#print axioms Polylog.Motion.tuned_period
#print axioms Polylog.Work.Scale.Valid.accurate
#print axioms Polylog.Work.Scale.bound_root
#print axioms Polylog.Work.Scale.bound_joint
#print axioms Polylog.Fund.Tape.epoch_feed
#print axioms Polylog.Fund.Tape.epoch_same
#print axioms Polylog.Fund.Samples.last_answer
#print axioms Polylog.Fund.Samples.trim_sound
#print axioms Polylog.Fund.Sheet.Ready.current
#print axioms Polylog.Fund.Sheet.Ready.seen
#print axioms Polylog.Fund.Sheet.Ready.sound
#print axioms Polylog.Fund.Sheet.Ready.failed
#print axioms Polylog.Fund.Tape.blocks.keep
#print axioms Polylog.Fund.Tape.depart
#print axioms Polylog.Fund.Sheet.banned.keep
#print axioms Polylog.Fund.Sheet.Ready.advanced
#print axioms Polylog.Fund.Sheet.Ready.permit
#print axioms Polylog.Fund.Sheet.report_birth
#print axioms Polylog.Fund.Sheet.Ready.barrier
#print axioms Polylog.Fund.Sheet.Ready.commit
#print axioms Polylog.Fund.Visit.Valid.repair
#print axioms Polylog.Fund.Registry.checked
#print axioms Polylog.Fund.Registry.approximation
#print axioms Polylog.Fund.Origin.Live.ready
#print axioms Polylog.Fund.Origin.Live.start
#print axioms Polylog.Fund.Tape.Certified.old
#print axioms Polylog.Fund.Tape.window
#print axioms Polylog.Fund.Sheet.solved_valid
#print axioms Polylog.Fund.Sheet.inner_seen
#print axioms Polylog.Fund.Sheet.old_legal
#print axioms Polylog.Fund.Sheet.window_legal
#print axioms Polylog.Fund.Sheet.projected
open Polylog Finset
private def testEpoch (i : ℕ) := if i < 2 then 7 else if i < 4 then 12 else 27
#guard Motion.recent testEpoch 0 == 0
#guard Motion.recent testEpoch 1 == 0
#guard Motion.recent testEpoch 2 == 2
#guard Motion.recent testEpoch 3 == 2
#guard Motion.recent testEpoch 4 == 4
#guard Motion.recent testEpoch 8 == 4
#guard Motion.recent (fun _ => 41) 19 == 0
private def epochTape : Fund.Tape ℕ :=
  ⟨fun i => range (i/2), fun i _ => i, 5, fun _ => 0, 0⟩
#guard epochTape.start 100 1 1 == 4
#guard (epochTape.epoch 100 1 1).N == 1
#guard (epochTape.epoch 100 1 1).f 0 (0,0) == 4
#guard (epochTape.epoch 100 1 1).f 1 (0,0) == 5
#guard (epochTape.epoch 201 1 1).N == 5
#guard (Work.chooseScale 1 1).bound == 16
#guard (Work.chooseScale 2 1).bound == 256
#guard (Work.chooseScale 3 2).bound == 4096
#guard (Work.chooseScale 4 2).meshSize > (Work.chooseScale 4 2).bound
#print axioms Polylog.Anchor.Table.inside
#print axioms Polylog.Anchor.Table.window_inside
#print axioms Polylog.Fund.Schedule.Current.inside
#print axioms Polylog.Fund.Page.Matches.windows
#print axioms Polylog.Anchor.IntervalData.compact_window
#print axioms Polylog.Anchor.IntervalData.bad_grow
#print axioms Polylog.Anchor.IntervalData.old_grow
#print axioms Polylog.Anchor.IntervalData.window_grow
#print axioms Polylog.Fund.Shelf.init
#print axioms Polylog.Fund.Shelf.Covers.prior
#print axioms Polylog.Fund.Shelf.Covers.after
#print axioms Polylog.Fund.Visit.Local.checked
#print axioms Polylog.Fund.Notebook.checked
#print axioms Polylog.Anchor.IntervalData.window_sub
#print axioms Polylog.Fund.Sheet.shift_end
#print axioms Polylog.Fund.Sheet.shift_domain
#print axioms Polylog.Fund.Sheet.full_valid
#print axioms Polylog.Work.Route.owner_old
#print axioms Polylog.Work.Route.owner_window
#print axioms Polylog.Work.Route.same_query
#print axioms Polylog.Fund.EventLog.earlier
#print axioms Polylog.Fund.EventLog.stored
#print axioms Polylog.Fund.EventLog.unchanged
#print axioms Polylog.Fund.EventLog.RootOK.save
#print axioms Polylog.Fund.Visit.Located.root
#print axioms Polylog.Fund.Lookup.root
#print axioms Polylog.Fund.Lookup.checked
#print axioms Polylog.Fund.Lookup.approximation
#print axioms Polylog.Fund.Sheet.reload_ready
#print axioms Polylog.Fund.Sheet.reload_loaded
#print axioms Polylog.Fund.Sheet.forest_end
#print axioms Polylog.Fund.Sheet.query_owner
#print axioms Polylog.Fund.EventLog.Running.live
#print axioms Polylog.Fund.EventLog.Running.loaded
#print axioms Polylog.Fund.EventLog.Running.located
#print axioms Polylog.Fund.EventLog.Running.first
#print axioms Polylog.Fund.Sheet.finish_le
open Polylog Finset
private def testScale12 : Work.Scale := ⟨2,2⟩
private def testDigit12 (k w i : ℕ) := Work.Digit.window 3 12 i testScale12.P k w
private def testOwner12 (k : ℕ) : Work.Owner := some ([],3,12,k)
#guard Work.Route.owner testScale12 [] == none
#guard Work.Route.owner testScale12 [Work.Digit.old 5 1 4] == none
#guard Work.Route.owner testScale12 [testDigit12 0 0 1] == testOwner12 0
#guard Work.Route.owner testScale12 [testDigit12 4 0 2] == testOwner12 4
#guard Work.Route.owner testScale12 [testDigit12 4 (testScale12.P-1) 7] == testOwner12 4
#guard Work.Route.owner testScale12 [Work.Digit.old 0 5 1,testDigit12 4 120 2] == testOwner12 4
private def query12 : Shared.Query ℕ := ⟨{1},{2},by simp,by simp⟩
private def firstNet12 : Shared.Net ℕ := .join .empty query12 {1,2} .empty
private def secondNet12 : Shared.Net ℕ := .join firstNet12 query12 {1,2} .empty
private def events12 : Fund.EventLog ℕ :=
  [(none,secondNet12),(testOwner12 4,firstNet12),(none,firstNet12)]
#guard (events12.read 0 none).size == 0
#guard (events12.read 1 none).size == 1
#guard (events12.read 2 none).size == 1
#guard (events12.read 3 none).size == 2
#guard (events12.read 1 (testOwner12 4)).size == 0
#guard (events12.read 2 (testOwner12 4)).size == 1
#guard (events12.read 3 (testOwner12 4)).size == 1
#guard (events12.read 3 (testOwner12 5)).size == 0
#guard ((events12.save (testOwner12 4) secondNet12).read 3 (testOwner12 4)).size == 1
#guard ((events12.save (testOwner12 4) secondNet12).read 4 (testOwner12 4)).size == 2
#print axioms Polylog.Fund.EventLog.past_length
#print axioms Polylog.Fund.EventLog.past_min
#print axioms Polylog.Fund.EventLog.past_twice
#print axioms Polylog.Fund.EventLog.past_read
#print axioms Polylog.Fund.EventLog.past_save
#print axioms Polylog.Fund.Lookup.Generated.past
#print axioms Polylog.Fund.Lookup.Generated.transition
#print axioms Polylog.Fund.Lookup.Generated.fresh
#print axioms Polylog.Fund.Lookup.Generated.path
#print axioms Polylog.Fund.Lookup.Generated.receipt
#print axioms Polylog.Fund.Sheet.raw_read
#print axioms Polylog.Fund.Sheet.reload_paths
open Polylog Finset
#guard (events12.past 0).length == 0
#guard (events12.past 2).length == 2
#guard (events12.past 7).length == 3
#guard ((events12.past 2).past 1).length == 1
#guard ((events12.past 2).past 3).length == 2
#guard ((events12.past 2).read 1 none).size == 1
#guard ((events12.past 2).read 2 (testOwner12 4)).size == 1
#guard (((events12.past 9).past 3).read 3 none).size == 2
#print axioms Polylog.Fund.Lookup.Generated.saved
#print axioms Polylog.Anchor.IntervalData.packedEnd
#print axioms Polylog.Fund.Sheet.packed_eq
#print axioms Polylog.Fund.Sheet.frame_eq
#print axioms Polylog.Fund.Sheet.oldTape_last
#print axioms Polylog.Fund.Sheet.oldTape_point
#print axioms Polylog.Fund.Sheet.oldTape_certified
#print axioms Polylog.Fund.Sheet.oldNeed_pos
#print axioms Polylog.Fund.Sheet.Window.grow
#print axioms Polylog.Fund.Sheet.Window.sub
#print axioms Polylog.Fund.Sheet.Window.last
#print axioms Polylog.Fund.Sheet.Window.point
#print axioms Polylog.Fund.Sheet.Window.fits
#print axioms Polylog.Fund.Sheet.Window.certified
#print axioms Polylog.Fund.Sheet.old_ready
#print axioms Polylog.Fund.Visit.old_local
#print axioms Polylog.Fund.Sheet.Window.supplied
#print axioms Polylog.Fund.Sheet.Window.ready
#print axioms Polylog.Fund.Sheet.Window.child_local
#print axioms Polylog.Fund.Visit.old_located
#print axioms Polylog.Fund.Sheet.Window.located
#print axioms Polylog.Fund.Visit.old_loaded
#print axioms Polylog.Fund.Sheet.Window.loaded
#print axioms Polylog.Fund.Sheet.prepared
#print axioms Polylog.Fund.Sheet.old_request
#print axioms Polylog.Fund.Sheet.window_request

#print axioms Polylog.Fund.Visit.descend
#print axioms Polylog.Fund.Visit.Supported.local_visit
#print axioms Polylog.Fund.Visit.Child.supported
#print axioms Polylog.Fund.EventLog.Running.supported
#print axioms Polylog.Fund.Track.supported
#print axioms Polylog.Fund.Track.parent
#print axioms Polylog.Fund.Lookup.picked
#print axioms Polylog.Fund.Lookup.picks
#print axioms Polylog.Fund.Lookup.prepared_of_read
#print axioms Polylog.Fund.Lookup.complete_of_local

#print axioms Polylog.Work.Frame.stamp_eq
#print axioms Polylog.Fund.Tape.Prefix.cut
#print axioms Polylog.Fund.Tape.Prefix.epoch
#print axioms Polylog.Fund.Tape.Prefix.position
#print axioms Polylog.Fund.Sheet.epoch_prefix
#print axioms Polylog.Fund.Track.aligned
#print axioms Polylog.Fund.Track.paths
#print axioms Polylog.Fund.Lookup.Generated.previous
#print axioms Polylog.Fund.Lookup.root_aligned
#print axioms Polylog.Fund.Lookup.Generated.compare
#print axioms Polylog.Fund.Track.strengthening
#print axioms Polylog.Fund.Track.follows
#print axioms Polylog.Fund.Track.local_visit
#print axioms Polylog.Fund.StableRoutes.complete
#print axioms Polylog.Fund.StableRoutes.approximation

#print axioms Polylog.Fund.Origin.agree
#print axioms Polylog.Fund.Origin.earlier
#print axioms Polylog.Fund.Visit.Child.tail
#print axioms Polylog.Fund.Visit.Child.nonroot
#print axioms Polylog.Fund.stable_of_preserves
#print axioms Polylog.Fund.Samples.at_spot
#print axioms Polylog.Fund.Samples.baseline_response
#print axioms Polylog.Fund.Samples.response_eq
#print axioms Polylog.Anchor.Table.unrank_pair
#print axioms Polylog.Anchor.Table.pair_eq

#print axioms Polylog.Fund.Sheet.roster_baseline
#print axioms Polylog.Fund.Sheet.replay_eq
#print axioms Polylog.Fund.Sheet.raw_log
#print axioms Polylog.Fund.Sheet.seed_eq
#print axioms Polylog.Fund.Visit.Level.common
#print axioms Polylog.Fund.Visit.Level.prior
#print axioms Polylog.Fund.Visit.Level.scene
#print axioms Polylog.Fund.Visit.Level.raw_forest
#print axioms Polylog.Fund.Visit.Level.response
#print axioms Polylog.Fund.Sheet.at_shift
#print axioms Polylog.Fund.Sheet.final_label
#print axioms Polylog.Fund.Visit.Phase.tags
#print axioms Polylog.Fund.Visit.Phase.tag_end
#print axioms Polylog.Fund.Visit.Phase.offset
#print axioms Polylog.Fund.Visit.Phase.span
#print axioms Polylog.Fund.Visit.Phase.joint
#print axioms Polylog.Motion.marked_same
#print axioms Polylog.Anchor.Table.trunc_flags
#print axioms Polylog.Anchor.Table.pad_pair
#print axioms Polylog.Anchor.Table.trunc_pad

#print axioms Polylog.Fund.Tape.Prefix.observe
#print axioms Polylog.Fund.Sheet.snapshot_eq
#print axioms Polylog.Fund.Sheet.snapshot_congr
#print axioms Polylog.Fund.Sheet.past_bad
#print axioms Polylog.Fund.Sheet.past_window
#print axioms Polylog.Fund.Visit.Phase.same_scene
#print axioms Polylog.Fund.Visit.Phase.same_table
#print axioms Polylog.Fund.Visit.Phase.same_bad
#print axioms Polylog.Fund.Visit.Phase.old_history
#print axioms Polylog.Fund.Visit.Phase.old_radius
#print axioms Polylog.Fund.Visit.Phase.window_history
#print axioms Polylog.Fund.Visit.Phase.window_radius
#print axioms Polylog.Work.Digit.coordinates
#print axioms Polylog.Fund.Visit.preserves
#print axioms Polylog.Fund.stable_routes
#print axioms Polylog.Fund.lookup_complete
#print axioms Polylog.Fund.reference_approximation

#print axioms Polylog.Fund.reference_local
#print axioms Polylog.Fund.reference_passes
#print axioms Polylog.Fund.reference_solver
#print axioms Polylog.Fund.Solver.optimal_trial
#print axioms Polylog.Fund.uniform_approximation
-- Query recovery uses only the baseline. Later arrivals and changed
-- current distances may not alter the rank. Invalid ranks return none.
private def grownScene : Anchor.Scene ℕ :=
  { tiny with Y := range 3, exc := {2}, d := fun _ _ => 0 }
#guard sampleTable.unrank tiny 0 == some (1,0)
#guard sampleTable.unrank grownScene.baseline 0 == sampleTable.unrank tiny 0
#guard sampleTable.unrank grownScene.baseline 1 == some (0,1)
#guard sampleTable.unrank tiny 2 == none
#guard sampleTable.unrank {tiny with Y₀ := ∅, order := []} 0 == none
private def movingTable : Anchor.Table ℕ :=
  {sampleTable with N := 8, path := fun i _ => i}
#guard (movingTable.truncate 3).path 0 (0,(0,1),1) == 0
#guard (movingTable.truncate 3).path 3 (0,(0,1),1) == 3
#guard (movingTable.truncate 3).path 8 (0,(0,1),1) == 3
#guard (movingTable.truncate 0).path 8 (0,(0,1),1) == 0
#guard (epochTape.observe 4 2 1).Y == range 2
#guard (epochTape.observe 4 2 1).baseline.Y == ∅
#guard (epochTape.observe 4 2 1).baseline.d 0 1 == 0
#print axioms Polylog.Fund.Sheet.Window.unique
#print axioms Polylog.Fund.Visit.Child.unique
#print axioms Polylog.Fund.Visit.allowed
#print axioms Polylog.Fund.Visit.windowFacts
#print axioms Polylog.Fund.Track.unique
#print axioms Polylog.Fund.Track.init
#print axioms Polylog.Fund.Track.tail
#print axioms Polylog.Fund.Track.nextChild
#print axioms Polylog.Fund.Track.agrees
#print axioms Polylog.scan_congr
#print axioms Polylog.Fund.Compute.trackAt
#print axioms Polylog.Fund.Compute.failedAt
#print axioms Polylog.Fund.Compute.preserves
#print axioms Polylog.Fund.Compute.stop
#print axioms Polylog.Fund.Compute.restart
#print axioms Polylog.Fund.solve_eq
#print axioms Polylog.Fund.executable_approximation

private def emptySolverCase : Graph (Fin 1) where
  verts := ∅
  pos _ _ := 0
  neg _ _ := 0
  hard _ _ := False
  pos_nn _ _ := le_rfl
  neg_nn _ _ := le_rfl

private instance : DecidableRel emptySolverCase.hard :=
  fun _ _ => isFalse (fun h => h)

#guard (Polylog.Fund.solve emptySolverCase 1 (by decide)).map (fun f => f 0) == some 0
#guard (Polylog.Fund.solve emptySolverCase 3 (by decide)).isSome
#guard Polylog.Work.Scale.meshSize (Polylog.Work.chooseScale 1 1) ≤ 4^(2+157)

#print axioms Polylog.Height.natural
#print axioms Polylog.Height.reciprocal
#print axioms Polylog.Shared.LP.Light.mono
#print axioms Polylog.Shared.LP.Light.add
#print axioms Polylog.Shared.LP.Light.sub
#print axioms Polylog.Shared.LP.Light.times
#print axioms Polylog.Shared.LP.Light.total
#print axioms Polylog.Shared.LP.LightRows.moved
#print axioms Polylog.Shared.LP.Light.average
#print axioms Polylog.Shared.LP.Light.inside
#print axioms Polylog.Shared.LP.light_edge
#print axioms Polylog.Shared.LP.Numbers.base
#print axioms Polylog.Shared.LP.Numbers.encode
#print axioms Polylog.Shared.LP.Numbers.root
#print axioms Polylog.Shared.LP.JointNumbers.header
#print axioms Polylog.Shared.LP.JointNumbers.part
#print axioms Polylog.Shared.LP.JointNumbers.rows
#print axioms Polylog.Shared.LP.Model.light_price
#print axioms Polylog.Shared.LP.Model.light_tangent
#print axioms Polylog.Shared.LP.Model.light_matrix
#print axioms Polylog.Shared.LP.Numbers.main
#print axioms Polylog.Shared.LP.JointNumbers.many
#print axioms Polylog.Shared.LP.of_full_input
#print axioms Polylog.Work.Scale.Valid.mesh_power
#print axioms Polylog.Work.Scale.Valid.mesh_digits
#print axioms Polylog.Work.Scale.mesh_polynomial
#print axioms Polylog.Shared.LP.Model.dense
#print axioms Polylog.Shared.LP.Numbers.dense_main
#print axioms Polylog.Shared.LP.JointNumbers.dense_many
#print axioms Polylog.Shared.LP.root_input

#guard Polylog.Shared.LP.matrixDigits 0 0 == 5
#guard Polylog.Shared.LP.Model.denseDigits 0 0 0 == 7
#guard Polylog.Shared.LP.meanDigits 2 == 10
#guard Polylog.Work.Scale.meshSize (Polylog.Work.chooseScale 2 3) ≤ 8^(8+157)

#print axioms Polylog.Fund.UnitFraction.divide
#print axioms Polylog.Fund.UnitFraction.height
#print axioms Polylog.Fund.UnitFraction.radius
#print axioms Polylog.Fund.UnitFraction.window
#print axioms Polylog.Fund.Track.fraction
#print axioms Polylog.Work.Scale.Valid.z_digits
#print axioms Polylog.Fund.Sheet.Ready.priceHeight
#print axioms Polylog.Fund.Sheet.Ready.radiusHeight
#print axioms Polylog.Fund.Sheet.Ready.numbers
#print axioms Polylog.Fund.Track.joint_input

#print axioms Polylog.Budget.searchLog_spec
#print axioms Polylog.Budget.runLog_spec
#print axioms Polylog.Fund.solveLog_spec
#print axioms Polylog.Fund.trial_bits
#print axioms Polylog.Fund.trial_bound

private def testCutoff (n k : ℕ) : Option (Fin 1 → ℕ) :=
  if n ≤ k then some (fun _ => k) else none

#guard (Polylog.Budget.runLog (testCutoff 0) 0).2 == [0]
#guard (Polylog.Budget.runLog (testCutoff 7) 6).2 == [6]
#guard (Polylog.Budget.runLog (testCutoff 3) 6).2 == [6,3,1,2]
#guard ((Polylog.Budget.runLog (testCutoff 3) 6).1.map fun f => f 0) == some 3
#guard (Polylog.Budget.runLog (testCutoff 6) 6).2 == [6,3,5]
#guard (Polylog.Fund.solveLog emptySolverCase 1 (by decide)).2 == []
#print axioms Polylog.Exact.rational_gap
#print axioms Polylog.Exact.at_threshold
#print axioms Polylog.Exact.face_test
#print axioms Polylog.Exact.Faces.nearest_zero
#print axioms Polylog.Exact.Faces.flag_straight
#print axioms Polylog.Exact.Faces.down
#print axioms Polylog.Exact.Faces.has_down
#print axioms Polylog.Exact.Faces.two_sided
#print axioms Polylog.Exact.Faces.rigid_of_maximal
#print axioms Polylog.Exact.Faces.grow_spec
#print axioms Polylog.Exact.Faces.Valid.minimum
#print axioms Polylog.Exact.Faces.Valid.attains_rigid
#print axioms Polylog.Exact.Faces.probe_iff
#print axioms Polylog.Exact.Faces.locate_exact
#print axioms Polylog.Exact.Faces.small_minimum
#print axioms Polylog.Exact.Faces.identifies
#print axioms Polylog.Exact.Faces.select_spec
#print axioms Polylog.Exact.Faces.viaTests_spec
#print axioms Polylog.Exact.Gram.det_le
#print axioms Polylog.Exact.Gram.regular
#print axioms Polylog.Exact.Gram.identity
#print axioms Polylog.Exact.Gram.recovery
#print axioms Polylog.Exact.Gram.inner
#print axioms Polylog.Exact.Gram.bounds
#print axioms Polylog.Exact.Gram.scalar_bound
#print axioms Polylog.Exact.Gram.cost_bound
#print axioms Polylog.Exact.Faces.cost_straight
#print axioms Polylog.Exact.Faces.Program.valid
#print axioms Polylog.Exact.Faces.Program.affine
#print axioms Polylog.Exact.Faces.Program.eval
#print axioms Polylog.Exact.Faces.Program.solution
#print axioms Polylog.Exact.Faces.Program.unique
#print axioms Polylog.Exact.Faces.Program.Small.matrix
#print axioms Polylog.Exact.Faces.Program.Small.target
#print axioms Polylog.Exact.Faces.Program.bounds
#print axioms Polylog.Exact.Faces.Program.optimize
#print axioms Polylog.Exact.Faces.Program.encoded
#print axioms Polylog.Exact.Faces.Program.question_iff
#print axioms Polylog.Exact.Faces.Program.question_height
#print axioms Polylog.Exact.Faces.Program.ask_correct
#print axioms Polylog.Exact.Faces.scanLog_spec
#print axioms Polylog.Exact.Faces.search_upper
#print axioms Polylog.Exact.Faces.selectLog_spec
#print axioms Polylog.Exact.Gram.limit_le
#print axioms Polylog.Exact.Gram.cap_le
#print axioms Polylog.Exact.Gram.levels
#print axioms Polylog.Exact.Faces.Question.zero_meets
#print axioms Polylog.Exact.Faces.Question.bounded_witness
#print axioms Polylog.Exact.Faces.Question.rescale_eval
#print axioms Polylog.Exact.Faces.Question.cube_iff
#print axioms Polylog.Exact.Faces.Question.rescale_height
#print axioms Polylog.Exact.Faces.Program.box_correct
#print axioms Polylog.Exact.Faces.Program.box_height
#print axioms Polylog.Exact.Faces.Program.query_count
#print axioms Polylog.Exact.Faces.Program.optimize_box
#print axioms Polylog.Exact.Faces.Program.magnitude_le
#print axioms Polylog.Exact.Faces.Program.question_bits

section
open Polylog.Exact Polylog.Exact.Faces

-- A loose cutoff admits a non-minimizing point on an edge.
#guard threshold 3 (1/2) == 5
#guard (5/9:ℚ)*3^2 ≤ threshold 3 (1/2)
#guard threshold 3 (2/3) == 6
#guard threshold 3 0 == 0
#guard threshold 2 (1/3) == 2

private def intervalTest (s : Finset (Unit ⊕ Unit)) (j : ℕ) : Bool :=
  decide (2 ≤ j ∧ Sum.inr () ∉ s)

private def intervalOrder : List (Unit ⊕ Unit) := [.inl (),.inr ()]

#guard locate intervalTest 4 == some 2
#guard select intervalOrder intervalTest 4 == some {.inl ()}
#guard select intervalOrder intervalTest 1 == none
#guard select (I := Unit) (K := Unit) [] (fun _ _ => true) 0 == some ∅
#guard select (I := Unit) (K := Unit) [] (fun _ _ => false) 0 == none
end

section
open Polylog.Exact Polylog.Exact.Faces
#guard (selectLog intervalOrder intervalTest 4).2.length == 5
#guard (selectLog intervalOrder intervalTest 1).2 == [(∅,1)]
#guard Gram.limit 0 0 1 == 1
#guard Gram.limit 2 1 3 == 18
#guard Gram.limit 2 2 1 == 8
end
#print axioms Polylog.Exact.Clear.positive
#print axioms Polylog.Exact.Clear.exact_integer
#print axioms Polylog.Exact.Clear.divides
#print axioms Polylog.Exact.Clear.eval
#print axioms Polylog.Exact.Clear.scaled
#print axioms Polylog.Exact.Clear.magnitude
#print axioms Polylog.Exact.Clear.rows
#print axioms Polylog.Exact.Clear.objective
#print axioms Polylog.Exact.Clear.small
#print axioms Polylog.Shared.LP.Model.constant_zero
#print axioms Polylog.Shared.LP.Model.covers
#print axioms Polylog.Shared.LP.Model.flags_length
#print axioms Polylog.Shared.LP.Model.integral_rows
#print axioms Polylog.Shared.LP.Model.integral_price
#print axioms Polylog.Shared.LP.Model.integral_size
#print axioms Polylog.Shared.LP.Model.integral_nn
#print axioms Polylog.Shared.LP.Model.decode_result
#print axioms Polylog.Shared.LP.Model.byBox_spec
#print axioms Polylog.Shared.LP.Model.calls_bound

section
open Polylog.Exact.Clear
private def aRow : Fin 2 → ℚ := ![-2/3,1/4]
#guard scale aRow (3/5) == 60
#guard integer 60 (-2/3) == -40
#guard integer 60 (1/4) == 15
#guard integer 60 (3/5) == 36
#guard scale (fun _ : Fin 0 => (0:ℚ)) (-1/3) == 3
#guard scale aRow 0 == 12
#guard (program (fun _ : Unit => aRow) (fun _ => 3/5) aRow).row () ![-1,0] == 4
#guard (program (fun _ : Unit => aRow) (fun _ => 3/5) aRow).cost ![0,1] == 3
end
#print axioms Polylog.Exact.Faces.positive_dual
#print axioms Polylog.Exact.Faces.Question.cube_real
#print axioms Polylog.Exact.Faces.Question.real_cube
#print axioms Polylog.Exact.Faces.Question.cube_iff_real
#print axioms Polylog.Shared.LP.Model.byRealBox_spec

#print axioms Polylog.Exact.UnitBox.pack_small
#print axioms Polylog.Exact.UnitBox.listing
#print axioms Polylog.Exact.UnitBox.pack_iff
#print axioms Polylog.Exact.UnitBox.pair_length
#print axioms Polylog.Exact.UnitBox.fields_length
#print axioms Polylog.Exact.UnitBox.fields_ofFn
#print axioms Polylog.Exact.UnitBox.scalar_length
#print axioms Polylog.Exact.UnitBox.row_length
#print axioms Polylog.Exact.UnitBox.encode_length
#print axioms Polylog.Exact.UnitBox.batch_length
#print axioms Polylog.Shared.LP.Model.queryRows_all
#print axioms Polylog.Shared.LP.Model.queryRows_length
#print axioms Polylog.Shared.LP.Model.key_length
#print axioms Polylog.Shared.LP.Model.key_bijective
#print axioms Polylog.Shared.LP.Model.asBox_iff
#print axioms Polylog.Shared.LP.Model.ask_correct
#print axioms Polylog.Shared.LP.Model.logCalls_spec
#print axioms Polylog.Shared.LP.Model.cap_bound
#print axioms Polylog.Shared.LP.Model.logCalls_bound
#print axioms Polylog.Shared.LP.Model.message_size
#print axioms Polylog.Shared.LP.Model.transcript_size
#print axioms Polylog.Shared.LP.Model.recoverByBird_eq
#print axioms Polylog.Shared.LP.Model.runBox_spec
#print axioms Polylog.Shared.LP.Model.runWords_spec
#print axioms Polylog.Shared.LP.Model.recovery_stages
#print axioms Polylog.Exact.Faces.Program.peak_iff
#print axioms Polylog.Exact.Faces.Program.peak_small
#print axioms Polylog.Exact.SavedBird.read_back
#print axioms Polylog.Exact.SavedBird.sum_same
#print axioms Polylog.Exact.SavedBird.stage_spec
#print axioms Polylog.Exact.SavedBird.agrees
#print axioms Polylog.Exact.SavedBird.det_correct
#print axioms Polylog.Exact.SavedBird.eval_eq
#print axioms Polylog.Exact.SavedBird.solve_eq
#print axioms Polylog.Exact.SavedBird.suffix
#print axioms Polylog.Exact.SavedBird.total
#print axioms Polylog.Exact.SavedBird.step_bound
#print axioms Polylog.Exact.SavedBird.stage_bound
#print axioms Polylog.Exact.SavedBird.stage_bits
#print axioms Polylog.Exact.SavedBird.system_bound
#print axioms Polylog.Exact.SavedBird.solve_stages
#print axioms Polylog.Exact.Faces.Question.relaxed_price
#print axioms Polylog.Exact.Faces.Question.relaxed_rows
#print axioms Polylog.Exact.Faces.Question.relaxed_small
#print axioms Polylog.Exact.Faces.Question.positive_gap
#print axioms Polylog.Exact.Faces.Question.relaxed_limit
#print axioms Polylog.Exact.Faces.Question.exact_of_approx
#print axioms Polylog.Fund.Page.window_unique
#print axioms Polylog.Fund.Page.at_unique
#print axioms Polylog.Fund.Page.at_level
#print axioms Polylog.Fund.Page.tickets_unique
#print axioms Polylog.Fund.Page.window_count
#print axioms Polylog.Fund.Page.at_count

section
open Polylog.Exact Polylog.Exact.UnitBox

#guard pair [true,false] [] == [true,true,true,false,false]
#guard scalar (-1) == [true,true,true,true,false,true]
#guard (scalar 0).length == 4
#guard encode ⟨0,0,fun _ _ => 0,fun _ => 0⟩ == [false,false,true,true,false]
#guard (encode ⟨1,0,fun _ _ => 0,fun _ => -1⟩).length == 23
#guard SavedBird.det 0 #[] == 1
#guard SavedBird.det 1 #[-7] == -7
#guard SavedBird.det 2 #[1,2,3,4] == -2
#guard SavedBird.det 3 #[1,2,3,4,5,6,7,8,9] == 0
#guard SavedBird.det 3 #[0,2,3,4,0,6,7,8,9] == 108

private def tallRows : Matrix (Fin 3) (Fin 2) ℤ := !![2,1;-1,3;5,-1]
private def tallSolve := SavedBird.solve [1,0] tallRows ![0,-1,1]
#guard tallSolve 0 == 1/7
#guard tallSolve 1 == -2/7

-- This test oracle tries zero and each boundary for a one-column system.
private def scalarOracle (q : Question) : Bool :=
  if h : q.cols = 1 then
    let j : Fin q.cols := ⟨0,by omega⟩
    let rows := List.finRange q.rows
    let test (x : ℚ) := decide (|x| ≤ 1) &&
      rows.all fun i => decide ((q.coeff i j : ℚ) * x ≤ q.rhs i)
    test 0 || rows.any (fun i => test ((q.rhs i : ℚ) / q.coeff i j))
  else false

private def oneSlack : Polylog.Shared.LP.Model (Fin 1) ℕ :=
  ⟨[],fun _ => Polylog.Shared.LP.Aff.lit (1/2),[0]⟩

#guard (oneSlack.runBox 2 scalarOracle).map (fun p => (p.1 0,p.2 0)) == some (1/2,1/4)
#guard (oneSlack.runBox 2 (fun _ => false)).isNone
#guard (oneSlack.transcript 2 (fun _ => false)).length == 1
end
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.matrix_cut_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.det_mono_posDef
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.det_bound_of_diameters
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridMatrix_error
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.robust_block_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rational_step_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rational_step_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridDenominator_size
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_block_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.determinant_budget
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve_sound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve_complete
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.bounded_data_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gapEpsilon_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.integerDecide_correct
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.dataHeight_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.pad_feasible
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boundedIntegerDecide_correct
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_center_height
#print axioms Polylog.Exact.Ellipsoid.store_eq
#print axioms Polylog.Exact.Ellipsoid.cycleStep_eq
#print axioms Polylog.Exact.Ellipsoid.iterate_step
#print axioms Polylog.Exact.Ellipsoid.loop_eq
#print axioms Polylog.Exact.Ellipsoid.test_eq
#print axioms Polylog.Exact.Ellipsoid.checkBox_eq
#print axioms Polylog.Exact.UnitBox.decideBox_correct
#print axioms Polylog.Exact.UnitBox.padded_height
#print axioms Polylog.Exact.UnitBox.log_bits
#print axioms Polylog.Exact.UnitBox.precision_cap
#print axioms Polylog.Exact.UnitBox.radius_cap
#print axioms Polylog.Exact.UnitBox.rounds_bound
#print axioms Polylog.Exact.UnitBox.grid_bound
#print axioms Polylog.Exact.UnitBox.beam_coeff
#print axioms Polylog.Exact.UnitBox.beam_state
#print axioms Polylog.Exact.UnitBox.state_size
#print axioms Polylog.Shared.LP.Model.ellipsoid_spec
#print axioms Polylog.Shared.LP.ellipsoid_main
#print axioms Polylog.Shared.LP.ellipsoid_many

section
open Polylog.Exact.UnitBox
#guard decideBox ⟨0,0,fun _ _ => 0,fun _ => 0⟩
#guard decideBox ⟨1,0,fun _ _ => 0,fun _ => 0⟩
#guard !(decideBox ⟨1,0,fun _ _ => 0,fun _ => -1⟩)
#guard decideBox ⟨0,2,fun _ _ => 0,fun _ => 0⟩
#guard decideBox ⟨1,1,fun _ _ => 1,fun _ => 0⟩
#guard decideBox ⟨1,1,fun _ _ => 2,fun _ => -1⟩

private def flatPrice : Polylog.Shared.LP.Model (Fin 1) ℕ :=
  ⟨[],fun _ => Polylog.Shared.LP.Aff.lit 0,[]⟩
#guard (flatPrice.ellipsoid 1).map (fun p => (p.1 0,p.2 0)) == some (0,0)
end

#print axioms Polylog.Exact.UnitBox.bounded_run
#print axioms Polylog.Exact.UnitBox.total_rounds
#print axioms Polylog.Shared.LP.Model.questions_encode
#print axioms Polylog.Shared.LP.Model.ellipsoid_bound

#print axioms Polylog.Work.Owner.before
#print axioms Polylog.Work.Owner.child_live
#print axioms Polylog.Work.Owner.owner_depth
#print axioms Polylog.Fund.EventLog.empty_mass
#print axioms Polylog.Fund.EventLog.Mass.one
#print axioms Polylog.Fund.EventLog.sum_saved
#print axioms Polylog.Fund.EventLog.Mass.transfer
#print axioms Polylog.Anchor.Table.all_pairs_bound
#print axioms Polylog.Fund.Sheet.supplier_injective
#print axioms Polylog.Fund.Sheet.suppliers_unique
#print axioms Polylog.Fund.Sheet.suppliers_count
#print axioms Polylog.Fund.Sheet.suppliers_deeper
#print axioms Polylog.Fund.Sheet.suppliers_belong
#print axioms Polylog.Fund.Sheet.splice_count
#print axioms Polylog.Work.Journal.register_failures
#print axioms Polylog.Fund.Visit.fresh_report
#print axioms Polylog.Fund.Visit.written
#print axioms Polylog.Fund.Visit.mass_step
#print axioms Polylog.Fund.Lookup.Generated.mass
#print axioms Polylog.Fund.Lookup.Generated.length_lt
#print axioms Polylog.Fund.Lookup.Generated.latest_size
#print axioms Polylog.Fund.Lookup.Generated.read_size
#print axioms Polylog.Fund.Lookup.Generated.stored_size
#print axioms Polylog.Fund.Compute.Good.read_size
#print axioms Polylog.Fund.Compute.Good.length_lt
#print axioms Polylog.Fund.Compute.Good.root_size
#print axioms Polylog.Fund.EventLog.weight_bound
#print axioms Polylog.Fund.Compute.Good.weight
#print axioms Polylog.Fund.Compute.Good.main_dimensions
#print axioms Polylog.Fund.Compute.Good.raw_size
#print axioms Polylog.Fund.Compute.Good.selected_size
#print axioms Polylog.Fund.Compute.Good.joint_dimensions
#print axioms Polylog.Anchor.Table.pair_coords
#print axioms Polylog.Fund.Visit.Child.same_ticket
#print axioms Polylog.Fund.Track.route_injective
#print axioms Polylog.Work.Journal.register_subset
#print axioms Polylog.Work.Journal.enclose
#print axioms Polylog.Work.Journal.legal_count
#print axioms Polylog.Fund.Compute.reach_count
#print axioms Polylog.Fund.Reader.site_suffix
#print axioms Polylog.Fund.Reader.sites_nodup
#print axioms Polylog.Fund.Reader.sites_reach
#print axioms Polylog.Fund.Compute.sweep_reads
#print axioms Polylog.Fund.Page.ticket_bound
#print axioms Polylog.Fund.Reader.children_bound
#print axioms Polylog.Fund.Reader.calls_bound
#print axioms Polylog.Fund.Compute.page_size
#print axioms Polylog.Fund.Compute.sweep_calls

#guard Work.Owner.depth none == 0
#guard Work.Owner.depth (testOwner12 4) == 1
#guard Work.Owner.depth (Work.Route.owner testScale12
  [testDigit12 1 0 0,Work.Digit.old 0 5 1,testDigit12 4 120 2]) == 3
#guard events12.weight == 4
#guard (events12.past 1).weight == 1
#guard (events12.save (testOwner12 4) secondNet12).weight == 6
#guard (Shared.Net.splice (fun _ => query12) {1,2}
  (fun t => events12.latest (testOwner12 t)) secondNet12 [4,5]).size == 5

#print axioms Polylog.StopsAt.clamp
#print axioms Polylog.StopsAt.offset
#print axioms Polylog.StopsAt.map
#print axioms Polylog.Motion.marked_stops
#print axioms Polylog.Anchor.IntervalData.frame_stops
#print axioms Polylog.Anchor.IntervalData.bad_stops
#print axioms Polylog.Anchor.IntervalData.old_stops
#print axioms Polylog.Anchor.IntervalData.window_stops
#print axioms Polylog.Fund.Tape.Stopped.epoch
#print axioms Polylog.Fund.EventLog.read_stops
#print axioms Polylog.Fund.Sheet.raw_stops
#print axioms Polylog.Fund.Samples.Stopped.trim
#print axioms Polylog.Fund.Samples.Stopped.answers
#print axioms Polylog.Fund.Samples.Stopped.points
#print axioms Polylog.Fund.Samples.Stopped.prices
#print axioms Polylog.Fund.EventLog.Running.stopped
#print axioms Polylog.Fund.Sheet.selected_stops
#print axioms Polylog.Fund.Sheet.path_stops
#print axioms Polylog.Fund.Sheet.shift_ge
#print axioms Polylog.Fund.Sheet.old_stops
#print axioms Polylog.Fund.Sheet.Window.stopped
#print axioms Polylog.Fund.Visit.Child.stopped
#print axioms Polylog.Fund.Track.stopped
#print axioms Polylog.Fund.Packed.length
#print axioms Polylog.Fund.Packed.covers
#print axioms Polylog.Fund.Packed.point_read
#print axioms Polylog.Fund.Packed.capture_at
#print axioms Polylog.Fund.Packed.capture_eq
#print axioms Polylog.Fund.Packed.rows_bound
#print axioms Polylog.Fund.Packed.cells_bound
#print axioms Polylog.Fund.Sheet.Ready.blank
#print axioms Polylog.Fund.Sheet.refill
#print axioms Polylog.Fund.same_visit
#print axioms Polylog.Fund.Visit.request_eq
#print axioms Polylog.Fund.Visit.data_eq
#print axioms Polylog.Fund.Visit.snapshot_ready
#print axioms Polylog.Fund.Visit.restore_eq
#print axioms Polylog.Fund.Track.cells
#print axioms Polylog.Fund.Track.restored
#print axioms Polylog.Fund.Packed.Vector.read_vector
#print axioms Polylog.Fund.Packed.unpack_store
#print axioms Polylog.Fund.Packed.get_collect
#print axioms Polylog.Fund.Packed.cells_list
#print axioms Polylog.Fund.Packed.Batch.cells_le
#print axioms Polylog.Fund.Packed.axes_length
#print axioms Polylog.Fund.Packed.axes_all
#print axioms Polylog.Fund.Samples.fromAnswers_eq
#print axioms Polylog.Fund.Samples.shifted_answers
#print axioms Polylog.Fund.Samples.replay_eq
#print axioms Polylog.Fund.Samples.batch_size
#print axioms Polylog.Fund.Samples.evaluate_eq
#print axioms Polylog.Fund.Samples.output_eq
#print axioms Polylog.Fund.Sheet.storedLevel_eq
#print axioms Polylog.Fund.Track.raw_constant
#print axioms Polylog.Fund.Track.storedPage_eq
#print axioms Polylog.Fund.Track.batch_bounds
#print axioms Polylog.Fund.Sheet.levelData_eq
#print axioms Polylog.Fund.Visit.active_old
#print axioms Polylog.Fund.Visit.active_window
#print axioms Polylog.Fund.Visit.Child.nextSnap_eq
#print axioms Polylog.Fund.Track.certificate
#print axioms Polylog.Fund.Track.rootSnapshot_eq
#print axioms Polylog.Fund.Track.Stored.size
#print axioms Polylog.Fund.Track.getStored_eq
#print axioms Polylog.Fund.Track.stored_agrees
#print axioms Polylog.Fund.Visit.Supported.slots_le
#print axioms Polylog.Fund.Visit.Supported.page_cost
#print axioms Polylog.Fund.Track.walkLog_spec
#print axioms Polylog.Fund.Track.visit_slots
#print axioms Polylog.Fund.Reader.site_depth
#print axioms Polylog.Fund.Compute.sweep_slots

section
open Polylog Polylog.Fund Polylog.Fund.Packed

private def inputTape : Tape (Fin 2) :=
  ⟨fun i => if i = 0 then {0} else {0,1},
    fun i p => min i 2 + 10*(p.1.val:ℚ) + (p.2.val:ℚ),2,fun i => (min i 2:ℕ),1/4⟩
#guard (capture inputTape).rows.size == 3
#guard (capture inputTape).cells == 20
#guard (capture inputTape).tape.clock 1000 == 2
#guard (capture inputTape).tape.f 0 (1,0) == 10
#guard (capture inputTape).tape.f 1 (0,1) == 2
#guard (capture inputTape).tape.f 2 (1,1) == 13
#guard (capture inputTape).tape.f 99 (1,0) == 12
#guard (capture inputTape).tape.Y 0 == {0}
#guard (capture inputTape).tape.Y 123 == {0,1}
#guard (capture (⟨fun _ => ∅,fun _ _ => 0,0,fun _ => 0,0⟩ : Tape (Fin 0))).cells == 1

private def testSeries (i : ℕ) : Shared.LP.Answer (Axis (Fin 2)) :=
  if i = 0 then some (fun p => (p.1.val:ℚ)+p.2.1.1.val,fun _ => 1/3)
  else none
private def testBatch := Packed.collect (axes (Fin 2)) 1 testSeries
#guard testBatch.rows.size == 2
#guard (testBatch.rows.toList.map cells).sum == 32
#guard (testBatch.get axes_all 0).map (fun p => (p.1 (0,(1,0),0),p.2 (0,(1,0),0))) == some (1,1/3)
#guard (testBatch.get axes_all 1).isNone
#guard (testBatch.get axes_all 77).isNone
end

#print axioms Polylog.Exact.fits_int
#print axioms Polylog.Exact.Gram.fits_recover
#print axioms Polylog.Shared.LP.Model.more_bits
#print axioms Polylog.Shared.LP.Model.bird_bits
#print axioms Polylog.Shared.LP.AnswerFits.mono
#print axioms Polylog.Shared.LP.AnswerFits.clock
#print axioms Polylog.Shared.LP.decode_fits
#print axioms Polylog.Shared.LP.Model.run_bits
#print axioms Polylog.Shared.LP.main_bits
#print axioms Polylog.Shared.LP.many_bits
#print axioms Polylog.Fund.Compute.Good.root_bits
#print axioms Polylog.Fund.Compute.Good.raw_bits
#print axioms Polylog.Fund.Compute.Good.selected_bits
#print axioms Polylog.Fund.Tape.Bounded.cut
#print axioms Polylog.Fund.Tape.Bounded.restrict
#print axioms Polylog.Fund.Compute.Good.clock_bound
#print axioms Polylog.Fund.Compute.Good.error_bound
#print axioms Polylog.Fund.Compute.Good.tape_bound
#print axioms Polylog.Fund.Compute.Good.first_bound
#print axioms Polylog.Fund.Compute.Good.window_bound
#print axioms Polylog.Fund.Compute.Good.tape_bits
#print axioms Polylog.Fund.Compute.Good.stored_bits
#print axioms Polylog.Fund.Packed.rational_length
#print axioms Polylog.Fund.Packed.mapped_length
#print axioms Polylog.Fund.Packed.answer_length
#print axioms Polylog.Fund.Packed.batch_length
#print axioms Polylog.Fund.Packed.entry_length
#print axioms Polylog.Fund.Packed.buffer_length
#print axioms Polylog.Fund.Compute.Good.buffer_bits
#print axioms Polylog.Fund.Compute.Good.batch_bits

section
open Polylog Polylog.Fund Polylog.Fund.Packed

#guard (rational 0).length == 4
#guard (rational 1).length == 6
#guard (rational (-3/5)).length == 10
#guard rational (3/5) != rational (-3/5)
#guard rational (6/10) == rational (3/5)
#guard (arrayWord #[]).length == 0
#guard (arrayWord #[0]).length == 10
#guard (batchWord (collect (axes (Fin 0)) 0 (fun _ => none))).length == 4
#guard (batchWord (collect (axes (Fin 0)) 0
  (fun _ => some (fun _ => 0,fun _ => 0)))).length == 6
#guard (bufferWord (capture (⟨fun _ => ∅,fun _ _ => 0,0,fun _ => 0,0⟩ :
    Tape (Fin 0)))).length == 31
#guard (mask ({1} : Finset (Fin 3))) == [false,true,false]
#guard (mask (∅ : Finset (Fin 0))) == []
#guard (Shared.LP.Model.resultBits 0 0 0) == 0

end

#print axioms Polylog.Fund.Packed.rational_eq
#print axioms Polylog.Fund.Packed.decode_rational
#print axioms Polylog.Fund.Packed.rational_unique
#print axioms Polylog.Fund.Packed.Numeric.sub_correct
#print axioms Polylog.Fund.Packed.Numeric.divide_correct
#print axioms Polylog.Fund.Packed.Numeric.primitives
#print axioms Polylog.Fund.Packed.fields_eq
#print axioms Polylog.Fund.Packed.lookup_eq
#print axioms Polylog.Fund.Packed.lookup_correct
#print axioms Polylog.Fund.Packed.polynomial_lookup
#print axioms Polylog.Fund.Packed.point_lookup
#print axioms Polylog.Fund.Packed.vector_lookup
#print axioms OAI.MetricKMedianRecovery.BitMachine.inputProjection
#print axioms OAI.MetricKMedianRecovery.BitMachine.randomProjection
#print axioms OAI.MetricKMedianRecovery.BitMachine.PolyComputes.comp
#print axioms OAI.MetricKMedianRecovery.BitMachine.PolyComputes.pair
#print axioms OAI.MetricKMedianRecovery.BitMachine.PolyComputes.cond
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.addition
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.multiplication
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.lessEqual
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.negation
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.inverse
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Lookup.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Lookup.run_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.IntegerArray.dotLists
#print axioms OAI.MetricKMedianRecovery.BitMachine.IntegerArray.sum

section
open Polylog.Fund.Packed Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.BitMachine
#guard Numeric.sub (twoRats (1/3,1/2)) == rational (-1/6)
#guard Numeric.sub (twoRats (-1/3,-1/3)) == rational 0
#guard Numeric.divide (twoRats (1/3,-2/5)) == rational (-5/6)
#guard Numeric.divide (twoRats (-7,0)) == rational 0
#guard BinaryRational.decode (rational (-17/13)) == -17/13
#guard BinaryRational.leWords (twoRats (-1/5,-1/6)) == [true]
#guard BinaryRational.leWords (twoRats (2,1)) == [false]
#guard WordList.Lookup.run (pair (Nat.bits 0) (arrayWord #[])) == []
#guard WordList.Lookup.run (pair (Nat.bits 0) (arrayWord #[0,-1/5])) == rational 0
#guard WordList.Lookup.run (pair (Nat.bits 1) (arrayWord #[0,-1/5])) == rational (-1/5)
#guard WordList.Lookup.run (pair (Nat.bits 2) (arrayWord #[0,-1/5])) == []
#guard WordList.Lookup.run (pair (Nat.bits 1000000) (arrayWord #[0,-1/5])) == []
end

#print axioms Polylog.Fund.Packed.TimeRead.read_list
#print axioms Polylog.Fund.Packed.TimeRead.read_rows
#print axioms Polylog.Fund.Packed.TimeRead.entry_nonempty
#print axioms Polylog.Fund.Packed.TimeRead.buffer_correct
#print axioms Polylog.Fund.Packed.TimeRead.buffer_polynomial
#print axioms Polylog.Fund.Packed.TimeRead.answer_nonempty
#print axioms Polylog.Fund.Packed.TimeRead.batch_correct
#print axioms Polylog.Fund.Packed.TimeRead.batch_polynomial
#print axioms Polylog.Fund.Packed.TimeRead.row_get

section
open Polylog Polylog.Fund Polylog.Fund.Packed
open Polylog.Fund.Packed.TimeRead

private def clockTest : Buffer (Fin 0) :=
  capture (⟨fun _ => ∅,fun _ _ => 0,1,fun i => (i:ℚ)/3,1/8⟩ : Tape (Fin 0))
private def batchTest := collect (axes (Fin 0)) 1
  (fun i => if i = 0 then some (fun _ => 0,fun _ => 0) else none)

#guard readBuffer (bufferInput (clockTest,0)) == entryWord (clockTest.atTime 0)
#guard readBuffer (bufferInput (clockTest,1)) == entryWord (clockTest.atTime 1)
#guard readBuffer (bufferInput (clockTest,5)) == entryWord (clockTest.atTime 1)
#guard readBuffer (bufferInput (clockTest,5)) != entryWord (clockTest.atTime 0)
#guard TimeRead.read (batchInput ⟨1,batchTest,0⟩) != [false]
#guard TimeRead.read (batchInput ⟨1,batchTest,1⟩) == [false]
#guard TimeRead.read (batchInput ⟨1,batchTest,65537⟩) == [false]

end

#print axioms Polylog.Fund.Packed.Numeric.scalars_eq
#print axioms Polylog.Fund.Packed.Numeric.input_bits
#print axioms Polylog.Fund.Packed.Numeric.sum_bits
#print axioms Polylog.Fund.Packed.Numeric.prefix_bound
#print axioms Polylog.Fund.Packed.Numeric.fold_add
#print axioms Polylog.Fund.Packed.Numeric.sum_correct
#print axioms Polylog.Fund.Packed.Numeric.products_correct
#print axioms Polylog.Fund.Packed.Numeric.zip_correct
#print axioms Polylog.Fund.Packed.Numeric.dot_correct
#print axioms Polylog.Fund.Packed.Numeric.clock_correct
#print axioms Polylog.Fund.Packed.Numeric.clock_value
#print axioms Polylog.Fund.Packed.Numeric.aggregates

section
open Polylog.Fund.Packed.Numeric
#guard inner (#[],#[]) == 0
#guard inner (#[1/3,1/2],#[3,-2]) == 0
#guard inner (#[1/3,1/2],#[3]) == 1
#guard inner (#[1/3],#[3,-2]) == 1
#guard inner (#[-3/5,1/3],#[1/2,2/5]) == -1/6
#guard (scalars ([] : List ℚ)).length == 0
#guard (scalars [1/2,-1/2]).length == 32
end

#print axioms Polylog.Exact.UnitBox.scalar_eq
#print axioms Polylog.Exact.UnitBox.row_eq
#print axioms Polylog.Exact.UnitBox.pack_eq
#print axioms Polylog.Exact.UnitBox.solve_eq
#print axioms Polylog.Exact.UnitBox.solves
#print axioms Polylog.Exact.UnitBox.polynomial_decision
#print axioms Polylog.Exact.UnitBox.decision_steps
#print axioms Polylog.Shared.LP.Model.reader_eq
#print axioms Polylog.Shared.LP.Model.run_bits_eq
#print axioms Polylog.Shared.LP.Model.transcript_eq
#print axioms Polylog.Exact.UnitBox.bitWork_le
#print axioms Polylog.Shared.LP.Model.decision_work
#print axioms Polylog.Shared.LP.Model.question_steps
#print axioms Polylog.Exact.UnitBox.matrices_uniform
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.run_bits
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.transposeWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_computes

section
open Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.BitMachine

private def decisionEmpty : Question := ⟨0,0,0,0⟩
private def decisionImpossible : Question := ⟨1,0,0,fun _ => -1⟩
private def decisionSigned : Question := ⟨1,2,fun _ i => if i = 0 then -7 else 8,fun _ => -3⟩

#guard scalar (-17) == BinaryRational.encode (-17)
#guard scalar 0 == BinaryRational.encode 0
#guard [decisionEmpty,decisionImpossible,decisionSigned].all fun q =>
  encode q == BinaryBoundedDecision.pack q.coeff q.rhs 1
#guard BinaryBoundedDecision.nword (encode decisionSigned) == [true,true]
#guard BinaryBoundedDecision.mword (encode decisionImpossible) == [true]
#guard BinaryBoundedDecision.rows (encode decisionEmpty) == []
#guard BinaryBoundedDecision.rows (encode decisionImpossible) != []
#guard BinaryBoundedDecision.bound (encode decisionSigned) == [true]

end

#print axioms Polylog.Exact.Faces.discounts_size
#print axioms Polylog.Exact.Faces.discounts_sum
#print axioms Polylog.Exact.Faces.prices_sum
#print axioms Polylog.Exact.Faces.discounts_find
#print axioms Polylog.Exact.Faces.prices_search
#print axioms Polylog.Exact.Faces.offers_length
#print axioms Polylog.Exact.Faces.offer_prices
#print axioms Polylog.Exact.Faces.offer_flags
#print axioms Polylog.Exact.Faces.scanOffers_eq
#print axioms Polylog.Exact.Faces.accept_le
#print axioms Polylog.Exact.Faces.fold_agree
#print axioms Polylog.Exact.Faces.scan_agree
#print axioms Polylog.Exact.Faces.Program.fixed_right
#print axioms Polylog.Exact.Faces.Program.fixed_bits
#print axioms Polylog.Exact.Faces.Program.fixed_equiv
#print axioms Polylog.Exact.Faces.Program.scan_fixed
#print axioms Polylog.Shared.LP.Model.oneScan_eq
#print axioms Polylog.Shared.LP.Model.runScan_eq
#print axioms Polylog.Shared.LP.Model.schedule_size

section
open Polylog.Exact.Faces

private def offerToy (s : Finset (Bool ⊕ Unit)) (j : ℕ) :=
  decide (5 ≤ j ∧ (Sum.inl true : Bool ⊕ Unit) ∉ s)
private def offerOrder : List (Bool ⊕ Unit) := [.inl true,.inl false,.inr ()]

#guard prices 0 == []
#guard prices 1 == [1]
#guard prices 13 == [7,3,2,1]
#guard prices 16 == [8,4,2,1,1]
#guard (prices 13).foldl (lowerPrice (offerToy ∅)) 13 == 5
#guard scanOffers offerOrder offerToy 4 == none
#guard scanOffers offerOrder offerToy 13 == some {.inl false,.inr ()}
#guard scanOffers offerOrder offerToy 5 == select offerOrder offerToy 5
#guard scanOffers offerOrder offerToy 13 == select offerOrder offerToy 13

end

#print axioms Polylog.Exact.Votes.code_length
#print axioms Polylog.Exact.Votes.code_snoc
#print axioms Polylog.Exact.Votes.history_length
#print axioms Polylog.Exact.Votes.step_eq
#print axioms Polylog.Exact.Votes.folded
#print axioms Polylog.Exact.Votes.compute_eq
#print axioms Polylog.Exact.Votes.run_eq
#print axioms Polylog.Exact.Votes.polynomial_scan
#print axioms Polylog.Exact.Votes.answers_length
#print axioms Polylog.Exact.Votes.answers_outputs
#print axioms Polylog.Exact.Faces.mask_next
#print axioms Polylog.Exact.Faces.replay_prefix
#print axioms Polylog.Exact.Faces.via_mask
#print axioms Polylog.Exact.Votes.hit_eq
#print axioms Polylog.Exact.Votes.choose_eq
#print axioms Polylog.Exact.Votes.pick_eq
#print axioms Polylog.Exact.Votes.Layout.debits
#print axioms Polylog.Exact.Votes.Layout.terms_eq
#print axioms Polylog.Exact.Votes.Layout.last_eq
#print axioms Polylog.Exact.Votes.Layout.prepare_eq
#print axioms Polylog.Exact.Votes.Layout.test_eq
#print axioms Polylog.Exact.Votes.Layout.decisions_polynomial
#print axioms Polylog.Exact.Faces.fromIndex_zip
#print axioms Polylog.Exact.Faces.fromIndex_append
#print axioms Polylog.Exact.Faces.flag_cost
#print axioms Polylog.Exact.Faces.flag_in
#print axioms Polylog.Exact.Faces.price_part
#print axioms Polylog.Exact.Faces.replay_parts
#print axioms Polylog.Shared.LP.Model.flags_nodup
#print axioms Polylog.Exact.UnitBox.start_append
#print axioms Polylog.Exact.UnitBox.packed_lines
#print axioms Polylog.Exact.Faces.Program.same_slot
#print axioms Polylog.Exact.Faces.Program.slot_eq
#print axioms Polylog.Exact.Faces.Program.charge_eq
#print axioms Polylog.Exact.Faces.Program.template_query
#print axioms Polylog.Shared.LP.Model.plan_implements
#print axioms Polylog.Shared.LP.Model.accepted_eq
#print axioms Polylog.Shared.LP.Model.finish_eq
#print axioms Polylog.Shared.LP.Model.decision_phase
#print axioms Polylog.Exact.Votes.cells_length
#print axioms Polylog.Exact.Votes.Layout.row_le
#print axioms Polylog.Exact.Votes.Layout.row_fits
#print axioms Polylog.Exact.Votes.Layout.price_size
#print axioms Polylog.Exact.Votes.Layout.integer_length
#print axioms Polylog.Exact.Votes.Layout.amount_fits
#print axioms Polylog.Exact.Votes.blanks_length
#print axioms Polylog.Exact.Votes.Layout.program_size
#print axioms Polylog.Exact.Faces.price_member
#print axioms Polylog.Exact.Faces.amounts_le
#print axioms Polylog.Exact.Faces.replay_le
#print axioms Polylog.Exact.Faces.Program.template_size
#print axioms Polylog.Shared.LP.Model.plan_query_size
#print axioms Polylog.Shared.LP.Model.job_size
#print axioms Polylog.Shared.LP.Model.decision_time

section
open Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine

private def rowSample : Choice := ⟨1,[true],[false,false]⟩
private def layoutSample : Layout :=
  ⟨[true],[rowSample],5,[],[(0,3),(1,1),(2,1)]⟩

#guard (code [false,true,true]).length == 12
#guard history (fun _ => false) [] 3 == [false,false,false]
#guard history (fun w => decide (w.length < 10)) [] 4 == [true,true,false,false]
#guard answers (fun _ => false) ([],0) == (false,[])
#guard enabled [true] 1 == false
#guard enabled [false,true] 1 == true
#guard chosen [true] rowSample == [false,false]
#guard chosen [true,true] rowSample == [true]
#guard pick (pairBits (code [], cells [rowSample])) == WordList.encode [[false,false]]
#guard pick (pairBits (code [false,true], cells [rowSample])) == WordList.encode [[true]]
#guard layoutSample.due [] == 5
#guard layoutSample.due [false,true] == 4
#guard layoutSample.due [true,true,true] == 0

end

section
open Polylog.Exact.Faces

private def sampleFlags : List (Bool ⊕ Unit) := [.inl true,.inr ()]
private def sampleRun (bs : List Bool) := replayMask (offers sampleFlags 5) 5 bs

#guard sampleRun [] == (∅,5)
#guard sampleRun [true] == (∅,2)
#guard sampleRun [false,true,true] == (∅,3)
#guard sampleRun [true,true,true,false,true] == ({.inr ()},0)
#guard sampleRun [false,false,true,true] == ({.inl true},4)
#guard sampleRun [true,true,true,true,true] == ({.inr (),.inl true},0)
#guard amounts (prices 5) 0 == [(0,3),(1,1),(2,1)]
#guard replayMask (offers sampleFlags 0) 0 [true] == ({.inl true},0)

end

#print axioms Polylog.Exact.SavedBird.det_polynomial
#print axioms Polylog.Exact.SavedBird.det_matches
#print axioms Polylog.Exact.SavedBird.det_equiv
#print axioms Polylog.Exact.SavedBird.replace_eq
#print axioms Polylog.Exact.SavedBird.rat_solve
#print axioms Polylog.Exact.SavedBird.dot_columns
#print axioms Polylog.Exact.SavedBird.normal_result
#print axioms Polylog.Exact.SavedBird.normal_eq
#print axioms Polylog.Exact.SavedBird.reconstruct_eq
#print axioms OAI.MetricKMedianRecovery.BirdInteger.spec_eq_det
#print axioms OAI.MetricKMedianRecovery.BirdInteger.iterate_height
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_height
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.determinant_eq
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterateWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateColWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.cramerWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.solveWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.solveWords_computes

section
open Polylog.Exact.SavedBird
open OAI.MetricKMedianRecovery.BitMachine

private def smallOrder : List (Fin 2) := [1,0]
private def fullRows : Matrix (Fin 3) (Fin 2) ℤ :=
  fun i j => if i.val = 2 then 1 else if i.val = j.val then 1 else 0
private def observations : Fin 3 → ℤ := fun i => if i = 0 then -3 else if i = 1 then 5 else 2
private def noRows : Matrix (Fin 0) (Fin 2) ℤ := 0

#guard det 0 #[] == 1
#guard det 1 #[-5] == -5
#guard det 2 #[2,-1,4,0] == 4
#guard solve smallOrder fullRows observations 0 == -3
#guard solve smallOrder fullRows observations 1 == 5
#guard solve smallOrder noRows 0 0 == 0
#guard solve smallOrder noRows 0 1 == 0
#guard columns (fun _ : Fin 0 => fun _ : Fin 1 => 0) == []
#guard columns (fun _ : Fin 2 => fun _ : Fin 0 => 0) == WordList.encode [[],[]]

end

#print axioms Polylog.Exact.Votes.Columns.assemble_eq
#print axioms Polylog.Exact.Votes.Columns.material_eq
#print axioms Polylog.Exact.Faces.Program.table_eq
#print axioms Polylog.Exact.Faces.Program.table_solution
#print axioms Polylog.Exact.Votes.Task.askAll_eq
#print axioms Polylog.Exact.Votes.Task.collect_eq
#print axioms Polylog.Exact.Votes.Task.optimize_eq
#print axioms Polylog.Exact.Votes.Task.polynomial
#print axioms Polylog.Exact.Faces.position_le
#print axioms Polylog.Shared.LP.Model.flag_listing
#print axioms Polylog.Shared.LP.Model.answer_set
#print axioms Polylog.Shared.LP.Model.optimize_primal
#print axioms Polylog.Shared.LP.Model.primal_result
#print axioms Polylog.Shared.LP.Model.primal_run
#print axioms Polylog.Shared.LP.Model.optimizer_steps
#print axioms Polylog.Exact.Votes.Columns.switch_length
#print axioms Polylog.Exact.Faces.Program.table_size
#print axioms Polylog.Shared.LP.Model.table_bound
#print axioms Polylog.Shared.LP.Model.optimizer_size
#print axioms Polylog.Shared.LP.Model.optimizer_time
#print axioms Polylog.Shared.LP.Model.coordinates_correct
#print axioms Polylog.Shared.LP.Model.prepared_polynomial
#print axioms Polylog.Shared.LP.Model.primal_correct

section
open Polylog.Exact.Votes
open Polylog.Fund.Packed
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine

private def smallColumns : Columns :=
  ⟨[[⟨1,rational (-5),rational 0⟩]], [⟨1,rational 4,rational 0⟩]⟩
private def valuesOf (bs : List Bool) :=
  Columns.assemble (pairBits (code bs,smallColumns.encode))

#guard valuesOf [] == valuesOf [true,false]
#guard valuesOf [true] == valuesOf [false]
#guard valuesOf [true,true] == valuesOf [false,true]
#guard valuesOf [true,true] != valuesOf [true,false]
#guard valuesOf [true,true] ==
  pairBits (WordList.encode [WordList.encode [rational (-5)]],WordList.encode [rational 4])
#guard WordList.Find.optionEncode (some []) != WordList.Find.optionEncode none
#guard Columns.assemble (pairBits (code [],Columns.encode ⟨[],[]⟩)) == pairBits ([],[])

end

#print axioms Polylog.Exact.BitNat.factorial_eq
#print axioms Polylog.Exact.Scales.scales_eq
#print axioms Polylog.Shared.LP.Model.dimension_length
#print axioms Polylog.Shared.LP.Model.scale_eq
#print axioms Polylog.Shared.LP.Model.scale_steps
#print axioms Polylog.Exact.BitNat.plus
#print axioms Polylog.Exact.BitNat.times
#print axioms Polylog.Exact.BitNat.fact
#print axioms Polylog.Exact.BitNat.power
#print axioms Polylog.Exact.Scales.machine

section
open Polylog.Exact.Scales

#guard den (input 0 0 1) == 1
#guard fee (input 0 0 1) == 0
#guard scale (input 0 0 1) == 2
#guard den (input 1 1 1) == 2
#guard fee (input 1 1 1) == 8
#guard scale (input 1 1 1) == 1184
#guard den (input 0 2 1) == 8
#guard fee (input 0 2 1) == 1024
#guard peak (input 7 3 65537) == 65537

end

#print axioms Polylog.Exact.Votes.Debit.advance_eq
#print axioms Polylog.Exact.Votes.Debit.fold_eq
#print axioms Polylog.Exact.Votes.Debit.lengths
#print axioms Polylog.Exact.Votes.Debit.partial_sum
#print axioms Polylog.Exact.Votes.Debit.choices_size
#print axioms Polylog.Exact.Votes.Debit.frame_bound
#print axioms Polylog.Exact.Votes.Debit.init_eq
#print axioms Polylog.Exact.Votes.Debit.cost_le
#print axioms Polylog.Exact.Votes.Debit.build_eq
#print axioms Polylog.Exact.Votes.Seed.layout_eq
#print axioms Polylog.Exact.Votes.Seed.steps_eq
#print axioms Polylog.Shared.LP.Model.initial_fee
#print axioms Polylog.Shared.LP.Model.marker_count
#print axioms Polylog.Shared.LP.Model.pack_seed
#print axioms Polylog.Shared.LP.Model.seed_result
#print axioms Polylog.Shared.LP.Model.seed_polynomial
#print axioms Polylog.Exact.Votes.Seed.size
#print axioms Polylog.Shared.LP.Model.seed_size
#print axioms Polylog.Shared.LP.Model.seed_time

section
open Polylog.Exact.Votes
open Polylog.Exact.Votes.Debit
open Polylog.Exact.Faces

#guard advance (frame 0 0 []) == frame 1 0 [Layout.debit (0,0)]
#guard advance (frame 2 13 []) == frame 3 6 [Layout.debit (2,7)]
#guard advance (frame 1 12 []) == frame 2 6 [Layout.debit (1,6)]
#guard advance (frame 0 1 []) == frame 1 0 [Layout.debit (0,1)]
#guard (blanks 4).foldl
  (OAI.MetricKMedianRecovery.BitMachine.WordList.Fold.operation one []) (frame 0 13 []) ==
  frame 4 0 (debits 0 (prices 13))
#guard (prices 65537).length == (Nat.bits 65537).length

end

#print axioms Polylog.Exact.Builds.apply
#print axioms Polylog.Exact.Builds.self
#print axioms Polylog.Exact.Builds.const
#print axioms Polylog.Exact.Builds.pull
#print axioms Polylog.Exact.Builds.change
#print axioms Polylog.Exact.Builds.next
#print axioms Polylog.Exact.Builds.trans
#print axioms Polylog.Exact.Builds.pair
#print axioms Polylog.Exact.Builds.fst
#print axioms Polylog.Exact.Builds.snd
#print axioms Polylog.Exact.Builds.pack
#print axioms Polylog.Exact.Builds.append
#print axioms Polylog.Exact.Builds.cons
#print axioms Polylog.Exact.Builds.toTM
#print axioms Polylog.Exact.series_eq
#print axioms Polylog.Exact.series_indices
#print axioms Polylog.Exact.series_lookup
#print axioms Polylog.Exact.Builds.indices
#print axioms Polylog.Exact.Builds.lookup
#print axioms Polylog.Exact.Builds.visit
#print axioms Polylog.Exact.Builds.plus
#print axioms Polylog.Exact.Builds.times
#print axioms Polylog.Exact.Builds.ofNat
#print axioms Polylog.Exact.Builds.product
#print axioms Polylog.Exact.Builds.negative
#print axioms Polylog.Exact.Builds.den
#print axioms Polylog.Exact.Builds.absNum
#print axioms Polylog.Exact.Builds.wordSize
#print axioms Polylog.Exact.Builds.left
#print axioms Polylog.Exact.Builds.right
#print axioms Polylog.Exact.Maximum.choose_eq
#print axioms Polylog.Exact.Maximum.folded
#print axioms Polylog.Exact.Maximum.fold_le
#print axioms Polylog.Exact.Maximum.high_le
#print axioms Polylog.Exact.Maximum.fold_length
#print axioms Polylog.Exact.Maximum.max_eq
#print axioms Polylog.Exact.Unary.fold
#print axioms Polylog.Exact.Unary.count_eq
#print axioms Polylog.Exact.Builds.count
#print axioms Polylog.Exact.Builds.maximum
#print axioms Polylog.Exact.Builds.prod
#print axioms Polylog.Exact.Builds.coeff
#print axioms Polylog.Exact.Builds.bound
#print axioms Polylog.Exact.Builds.vector_mul
#print axioms Polylog.Exact.Builds.vector_neg
#print axioms Polylog.Exact.Builds.vector_zeros
#print axioms Polylog.Exact.Builds.get
#print axioms Polylog.Exact.Builds.positions
#print axioms Polylog.Exact.Builds.denominatorList
#print axioms Polylog.Exact.Builds.scale
#print axioms Polylog.Exact.Builds.clear
#print axioms Polylog.Exact.Builds.maxPair
#print axioms Polylog.Exact.Builds.magnitude
#print axioms Polylog.Exact.Builds.magnitudes
#print axioms Polylog.Exact.Builds.intCoeff
#print axioms Polylog.Exact.Builds.intRhs
#print axioms Polylog.Exact.Builds.rowMax
#print axioms Polylog.Exact.peak_rows
#print axioms Polylog.Exact.Builds.rows
#print axioms Polylog.Exact.Builds.prices
#print axioms Polylog.Exact.Builds.integral
#print axioms Polylog.Exact.Builds.peak
#print axioms Polylog.Exact.Builds.dimensions
#print axioms Polylog.Exact.Dense.Instance.clear_eq
#print axioms Polylog.Exact.Dense.Instance.readRows
#print axioms Polylog.Exact.Dense.Instance.readPrice
#print axioms Polylog.Exact.Dense.Instance.readDimensions
#print axioms Polylog.Exact.Dense.Instance.readScales
#print axioms Polylog.Exact.Dense.Instance.readDen
#print axioms Polylog.Exact.Dense.Instance.readCap
#print axioms Polylog.Exact.Dense.Instance.readScale
#print axioms Polylog.Exact.put_one
#print axioms Polylog.Exact.Builds.units
#print axioms Polylog.Exact.Builds.attach
#print axioms Polylog.Exact.Faces.position_get
#print axioms Polylog.Exact.Dense.Instance.series_rows
#print axioms Polylog.Exact.Dense.Instance.series_cols
#print axioms Polylog.Exact.Dense.Instance.series_flags
#print axioms Polylog.Exact.Dense.Instance.extended
#print axioms Polylog.Exact.Dense.Instance.position_eq
#print axioms Polylog.Exact.Dense.Instance.flags
#print axioms Polylog.Exact.Dense.Instance.tagged_flags
#print axioms Polylog.Exact.Dense.Instance.toggle_eq
#print axioms Polylog.Exact.Dense.Instance.targets_build
#print axioms Polylog.Exact.Dense.Instance.one_column
#print axioms Polylog.Exact.Dense.Instance.columns_build
#print axioms Polylog.Exact.Dense.Instance.table_eq
#print axioms Polylog.Exact.Dense.Instance.table_build
#print axioms Polylog.Exact.Builds.intVector_mul
#print axioms Polylog.Exact.Builds.rescale
#print axioms Polylog.Exact.Builds.flip
#print axioms Polylog.Exact.Builds.off
#print axioms Polylog.Exact.Dense.Instance.coeff_eq
#print axioms Polylog.Exact.Dense.Instance.line_eq
#print axioms Polylog.Exact.Dense.Instance.main_build
#print axioms Polylog.Exact.Dense.Instance.costs_build
#print axioms Polylog.Exact.Dense.Instance.price_eq
#print axioms Polylog.Exact.Dense.Instance.base_eq
#print axioms Polylog.Exact.Dense.Instance.price_build
#print axioms Polylog.Exact.Dense.Instance.slot_build
#print axioms Polylog.Exact.Dense.Instance.slot_eq
#print axioms Polylog.Exact.Dense.Instance.list_eq
#print axioms Polylog.Exact.Dense.Instance.cells_build
#print axioms Polylog.Exact.Dense.Instance.rowCount_eq
#print axioms Polylog.Exact.Dense.Instance.start_build
#print axioms Polylog.Exact.Dense.Instance.header_eq
#print axioms Polylog.Exact.Dense.Instance.header_build
#print axioms Polylog.Exact.Dense.Instance.seed_build
#print axioms Polylog.Exact.Dense.Instance.optimizer
#print axioms Polylog.Exact.Dense.Instance.uniform
#print axioms Polylog.Shared.LP.Model.dense_polynomial
#print axioms Polylog.Shared.LP.Model.dense_optimizer
#print axioms Polylog.Exact.Dense.scalar_size
#print axioms Polylog.Exact.Dense.series_size
#print axioms Polylog.Exact.Dense.vector_size
#print axioms Polylog.Exact.Dense.linear_size
#print axioms Polylog.Exact.Dense.Instance.size
#print axioms Polylog.Exact.Dense.Instance.time_bound
#print axioms Polylog.Exact.Agree.rank_inj
#print axioms Polylog.Exact.Agree.pair
#print axioms Polylog.Exact.Agree.absent_eq
#print axioms Polylog.Exact.ShortFold.bounded
#print axioms Polylog.Exact.ShortFold.eq
#print axioms Polylog.Exact.KeepLast.short
#print axioms Polylog.Exact.KeepLast.folded
#print axioms Polylog.Exact.KeepLast.eq
#print axioms Polylog.Exact.Join.short
#print axioms Polylog.Exact.Join.folded
#print axioms Polylog.Exact.Join.eq
#print axioms Polylog.Exact.SparseBits.negate_eq
#print axioms Polylog.Exact.SparseBits.keeper_eq
#print axioms Polylog.Exact.SparseBits.retain_eq
#print axioms Polylog.Exact.SparseBits.names_eq
#print axioms Polylog.Exact.SparseBits.gather_eq
#print axioms Polylog.Exact.SparseBits.identifiers_eq
#print axioms Polylog.Exact.SparseBits.select_eq
#print axioms Polylog.Exact.SparseBits.masked_eq
#print axioms Polylog.Exact.SparseBits.expand_eq
#print axioms Polylog.Exact.SparseBits.in_order
#print axioms Polylog.Exact.SparseBits.data_eq
#print axioms Polylog.Exact.SparseBits.price_eq
#print axioms Polylog.Exact.SparseBits.line_eq
#print axioms Polylog.Exact.SparseBits.prepare_eq
#print axioms Polylog.Exact.SparseBits.uniform
#print axioms Polylog.Shared.LP.Model.sparse_polynomial
#print axioms Polylog.Shared.LP.Model.sparse_optimizer

section
open Polylog.Exact
open OAI.MetricKMedianRecovery.BitMachine

#guard Maximum.high [] == 0
#guard Maximum.high [1,5,0,9,9,2] == 9
#guard Maximum.choose (WordList.Fold.pack [] (Nat.bits 7) (Nat.bits 2)) == Nat.bits 7
#guard (WordList.Fold.operation Unary.tick [] [true] []) == [true,true]
#guard Clear.scale (fun i : Fin 2 => if i = 0 then 1/3 else -2/3) (5/7) == 63
#guard Clear.integer 63 (-2/3) == -42
#guard Clear.scale (fun _ : Fin 0 => 0) (-5/7) == 7
#guard vector (Equiv.refl (Fin 0)) (fun _ => 1) == []
#guard vector (Equiv.refl (Fin 2)) (fun i => if i = 0 then -3/2 else 1/5) ==
  WordList.encode [BinaryRational.encode (-3/2),BinaryRational.encode (1/5)]
#guard dense (Equiv.refl (Fin 0)) (Equiv.refl (Fin 1))
    (fun _ _ => 0) (fun _ => 0) (fun _ => 0) !=
  dense (Equiv.refl (Fin 1)) (Equiv.refl (Fin 0))
    (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
end
section
open Polylog.Exact Polylog.Exact.SparseBits
open Polylog.Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine

#guard Agree.test (pairBits ([],[]))
#guard !Agree.test (pairBits ([],[false]))
#guard !Agree.test (pairBits ([true,false],[true]))
#guard Agree.test (pairBits ([false,true,false],[false,true,false]))
#guard (Join.snoc (WordList.Fold.pack [] [false,true] [true])) == [true,false,true]
#guard ([[true],[],[true],[false],[]] : List (List Bool)).dedup == [[true],[false],[]]
#guard coefficient (.mass 3 : Var Unit) [(1/3,.mass 3),(4,.mass 5),(-1/2,.mass 3)] == -1/6
#guard coefficient (.mass 5 : Var Unit) [(1,.mass 5),(-1,.mass 5)] == 0
#guard coefficient (.mass 4 : Var Unit) [] == 0
#guard (keys (retainPrice ([] : Rows Unit) (Aff.mass 7))) == [.mass 7]
#guard select (pairBits ([false],pairBits ([false],BinaryRational.encode (-3/5)))) ==
  BinaryRational.encode (-3/5)
#guard select (pairBits ([],pairBits ([false],BinaryRational.encode (-3/5)))) ==
  BinaryRational.encode 0
end

#print axioms Polylog.Shared.LP.read_decoded
#print axioms Polylog.Shared.LP.decoded_terms
#print axioms Polylog.Shared.LP.decoded_eval
#print axioms Polylog.Exact.SparseBits.dot_vector
#print axioms Polylog.Exact.SparseBits.encoded_vector
#print axioms Polylog.Exact.SparseBits.evaluate_eq
#print axioms Polylog.Exact.SparseBits.evaluate_all
#print axioms Polylog.Exact.SparseBits.answer_eq
#print axioms Polylog.Exact.SparseBits.observe_uniform
#print axioms Polylog.Shared.LP.Model.forms_eq
#print axioms Polylog.Shared.LP.Model.observed_eq
#print axioms Polylog.Shared.LP.Model.request_polynomial

section
open Polylog.Shared.LP

#guard Aff.eval (decode ([] : Rows Unit) (fun _ => 91))
    (Aff.mk 7 [(1,.mass 0),(-3,.entry 1 () ())]) == 7
#guard Aff.eval (decode [(Aff.mass 2 : Aff Unit)] (fun _ => 3/7))
    (Aff.mk (-1) [(1,.mass 2),(2,.mass 9),(1,.mass 2)]) == -1/7
#guard Aff.eval (decode [(Aff.mass 2 : Aff Unit)] (fun _ => 3/7))
    (Aff.mk 4 [(1,.mass 2),(-1,.mass 2)]) == 4
#guard Model.values [2,0,2] ((fun i : ℕ => i+1),(fun i : ℕ => -(i:ℚ))) ==
  [3,1,3,-2,0,-2]
#guard Model.vectorCode (some []) == [true]
#guard Model.vectorCode none == []
end

#print axioms Polylog.Exact.Compile.walk_eq
#print axioms Polylog.Exact.Compile.collect_eq
#print axioms Polylog.Exact.Tag.on_image
#print axioms Polylog.Exact.Tag.injective
#print axioms Polylog.Exact.Tag.separate_injective
#print axioms Polylog.Exact.Compile.slot_parts
#print axioms Polylog.Exact.Compile.move_injective
#print axioms Polylog.Exact.Compile.disjoint
#print axioms Polylog.Exact.Compile.location_inj
#print axioms Polylog.Exact.Compile.tag_inj
#print axioms Polylog.Exact.Compile.lifted
#print axioms Polylog.Exact.Compile.epigraph
#print axioms Polylog.Exact.Compile.plus_eq
#print axioms Polylog.Exact.Compile.literal_eq
#print axioms Polylog.Exact.Compile.times_eq
#print axioms Polylog.Exact.Compile.minus_eq
#print axioms Polylog.Exact.Compile.renameRow_eq
#print axioms Polylog.Exact.Compile.renameRows_eq
#print axioms Polylog.Exact.Compile.indices_eq
#print axioms Polylog.Exact.Compile.ratio_eq
#print axioms Polylog.Exact.Compile.grid_eq
#print axioms Polylog.Exact.Compile.single_eq
#print axioms Polylog.Exact.Compile.batch_eq
#print axioms Polylog.Exact.Compile.tangents_eq
#print axioms Polylog.Exact.Compile.cell_eq
#print axioms Polylog.Exact.Compile.extra_eq
#print axioms Polylog.Exact.Compile.expandOne_eq
#print axioms Polylog.Exact.Compile.paired_eq
#print axioms Polylog.Exact.Compile.identifiers_eq
#print axioms Polylog.Exact.Compile.sum_q
#print axioms Polylog.Exact.Compile.objective_eq
#print axioms Polylog.Exact.Compile.price_eq
#print axioms Polylog.Exact.Compile.forms_eq
#print axioms Polylog.Exact.Compile.constraints_eq
#print axioms Polylog.Exact.Compile.request_eq
#print axioms Polylog.Exact.Compile.uniform
#print axioms Polylog.Shared.LP.Model.grid_polynomial
#print axioms Polylog.Exact.Compile.pair_injection
#print axioms Polylog.Exact.Compile.bits_injection
#print axioms Polylog.Exact.Compile.duo_injection
#print axioms Polylog.Exact.Compile.varKey_injection
#print axioms Polylog.Exact.Compile.mass_eq
#print axioms Polylog.Exact.Compile.entry_eq
#print axioms Polylog.Exact.Compile.equal_eq
#print axioms Polylog.Exact.Compile.atMost_eq
#print axioms Polylog.Exact.Compile.append_rows
#print axioms Polylog.Exact.Compile.each_eq
#print axioms Polylog.Exact.Compile.cross_eq
#print axioms Polylog.Exact.Compile.collected
#print axioms Polylog.Exact.Compile.sumRows_eq
#print axioms Polylog.Exact.Compile.total_eq
#print axioms Polylog.Exact.Compile.vertices_eq
#print axioms Polylog.Exact.Compile.charge_eq
#print axioms Polylog.Exact.Compile.cost_eq
#print axioms Polylog.Exact.Compile.hardEdge_eq
#print axioms Polylog.Exact.Compile.hardSite_eq
#print axioms Polylog.Exact.Compile.rootRows_eq
#print axioms Polylog.Exact.Compile.matrixRequests_eq
#print axioms Polylog.Exact.Compile.assemble_eq
#print axioms Polylog.Exact.Compile.uniform_root
#print axioms Polylog.Exact.Compile.fetch_eq
#print axioms Polylog.Exact.Compile.positive_eq
#print axioms Polylog.Exact.Compile.span2
#print axioms Polylog.Exact.Compile.span3
#print axioms Polylog.Exact.Compile.card_eq
#print axioms Polylog.Exact.Compile.meanLine_eq
#print axioms Polylog.Exact.Compile.average_eq
#print axioms Polylog.Exact.Compile.insideCost_eq
#print axioms Polylog.Exact.Compile.bounds_eq
#print axioms Polylog.Exact.Compile.diagonal_eq
#print axioms Polylog.Exact.Compile.reflect_eq
#print axioms Polylog.Exact.Compile.triangle_eq
#print axioms Polylog.Exact.Compile.costCell_eq
#print axioms Polylog.Exact.Compile.costLine_eq
#print axioms Polylog.Exact.Compile.basicRows_eq
#print axioms Polylog.Exact.Compile.linkRows_eq
#print axioms Polylog.Exact.Compile.edgeRows_eq
#print axioms Polylog.Exact.Compile.emitOne_eq
#print axioms Polylog.Exact.Compile.emitMany_eq
#print axioms Polylog.Exact.Compile.prepare_eq
#print axioms Polylog.Exact.Compile.uniform_decision
#print axioms Polylog.Exact.Compile.fresh_eq
#print axioms Polylog.Exact.Compile.uniform_initial
#print axioms Polylog.Shared.LP.initial_polynomial
#print axioms Polylog.Exact.Fill.fold_eq
#print axioms Polylog.Exact.Fill.run_eq
#print axioms Polylog.Exact.Fill.reach_eq
#print axioms Polylog.Exact.Fill.log_eq
#print axioms Polylog.Exact.Fill.twice_eq
#print axioms Polylog.Exact.Fill.mesh_cap
#print axioms Polylog.Exact.Fill.mesh_eq
#print axioms Polylog.Exact.ScaleInput.product_eq
#print axioms Polylog.Exact.ScaleInput.sum_eq
#print axioms Polylog.Exact.ScaleInput.high_eq
#print axioms Polylog.Exact.ScaleInput.prod_eq
#print axioms Polylog.Exact.ScaleInput.add_eq
#print axioms Polylog.Exact.ScaleInput.factors_eq
#print axioms Polylog.Exact.ScaleInput.rowDen_eq
#print axioms Polylog.Exact.ScaleInput.den_eq
#print axioms Polylog.Exact.ScaleInput.ticks_eq
#print axioms Polylog.Exact.ScaleInput.both_eq
#print axioms Polylog.Exact.ScaleInput.rowCost_eq
#print axioms Polylog.Exact.ScaleInput.high_eq_graph
#print axioms Polylog.Exact.ScaleInput.mesh_eq
#print axioms Polylog.Exact.ScaleInput.makeTrial_eq
#print axioms Polylog.Exact.ScaleInput.uniform_trial
#print axioms Polylog.Exact.ScaleInput.start_eq
#print axioms Polylog.Exact.ScaleInput.uniform_first
#print axioms Polylog.Exact.ScaleInput.set_size
#print axioms Polylog.Exact.ScaleInput.node_injective
#print axioms Polylog.Exact.ScaleInput.node_length
#print axioms Polylog.Exact.ScaleInput.weight_size
#print axioms Polylog.Exact.ScaleInput.site_size
#print axioms Polylog.Exact.ScaleInput.graph_size
#print axioms Polylog.Exact.ScaleInput.first_spec

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared.LP

private def gridExample : Model Unit Bool :=
  ⟨[],fun b => if b then Aff.mass 0 else Aff.lit (3/7),[true,false,true]⟩

private def gridNames : Var Unit → List Bool
  | .mass i => false :: i.bits
  | .entry i _ _ => true :: i.bits

#guard (gridExample.build 0).length == 3
#guard (gridExample.build 3).length == 12
#guard gridExample.price.terms == [(1,.mass (slot 1 1)),(1,.mass (slot 1 0))]
#guard (gridExample.q true).terms == [(1,.mass (slot 1 0))]
#guard (gridExample.forms gridExample.order).length == 6
#guard Compile.ratio (pairBits (Nat.bits 0,Nat.bits 0)) == BinaryRational.encode 0
#guard Compile.ratio (pairBits (Nat.bits 6,Nat.bits 4)) == BinaryRational.encode (2/3)
#guard Compile.times (BinaryRational.encode 0) (SparseBits.row gridNames (Aff.mass 2)) ==
  SparseBits.row gridNames ⟨0,[(0,.mass 2)]⟩
#guard Compile.minus (SparseBits.row gridNames (Aff.lit (1/3)))
    (SparseBits.row gridNames (Aff.lit (1/2))) == SparseBits.row gridNames (Aff.lit (-1/6))
#guard Compile.baseVar [] != [false,true]
#guard Compile.renameRow Compile.baseVar (SparseBits.row gridNames (Aff.mass 4)) ==
  SparseBits.row (Compile.baseVar ∘ gridNames) (Aff.mass 4)
#guard Compile.paired [] == []
#guard Compile.forms [] == []
#guard Compile.identifiers (WordList.encode (gridExample.order.map
    (Compile.record gridExample gridNames (fun b => [b])))) ==
  WordList.encode [[true],[false],[true]]
end

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared.LP

private def nodeWord (b : Bool) : List Bool := [b]
private def costWord (p n : ℚ) := pairBits
  (nodeWord false,pairBits (BinaryRational.encode p,BinaryRational.encode n))

#guard Compile.varKey nodeWord (.mass 0) != Compile.varKey nodeWord (.entry 0 false false)
#guard Compile.varKey nodeWord (.entry 3 true false) != Compile.varKey nodeWord (.entry 3 false true)
#guard Compile.entry (Nat.bits 2) (pairBits ([true],[false])) ==
  SparseBits.row (Compile.varKey nodeWord) (Aff.entry 2 true false)
#guard Compile.crossInner (pairBits (WordList.encode [[true],[false]],[false])) ==
  WordList.encode [pairBits ([false],[true]),pairBits ([false],[false])]
#guard Compile.hardEdge (pairBits ([true],[false])) ==
  SparseBits.rows (Compile.varKey nodeWord) (eqRow (Aff.entry 0 true false) (Aff.lit 1))
#guard Compile.charge (pairBits ([true],costWord (2/5) (1/3))) ==
  SparseBits.row (Compile.varKey nodeWord)
    ⟨1/3,[(2/5,.entry 0 true false),(-1/3,.entry 0 true false)]⟩
#guard Compile.charge (pairBits ([true],costWord 0 0)) ==
  SparseBits.row (Compile.varKey nodeWord) ⟨0,[(0,.entry 0 true false),(0,.entry 0 true false)]⟩
#guard Compile.vertices [] == []
end

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared Polylog.Shared.LP

private def boolID (u : Bool) := [u]
private def oneQuery : Query Bool := ⟨{true},{false},by simp,by simp⟩

#guard Compile.matchesKey (pairBits ([false],pairBits ([false],[true])))
#guard !Compile.matchesKey (pairBits ([],pairBits ([false],[true])))
#guard Compile.diagonal (pairBits (Nat.bits 7,[true])) ==
  SparseBits.rows (Compile.varKey boolID) (eqRow (Aff.entry 7 true true) (Aff.lit 0))
#guard Compile.bounds (pairBits (Nat.bits 7,pairBits ([false],[true]))) ==
  SparseBits.rows (Compile.varKey boolID)
    (leRow (Aff.lit 0) (Aff.entry 7 false true) ++ leRow (Aff.entry 7 false true) (Aff.mass 7))
#guard Compile.link (pairBits (pairBits (Nat.bits 0,Nat.bits 1),pairBits ([true],[false]))) ==
  SparseBits.rows (Compile.varKey boolID) (leRow (Aff.entry 1 true false) (Aff.entry 0 true false))
#guard Compile.reflect (pairBits (Nat.bits 2,pairBits ([true],[false]))) ==
  SparseBits.rows (Compile.varKey boolID) (eqRow (Aff.entry 2 true false) (Aff.entry 2 false true))
#guard Compile.triangle (pairBits (Nat.bits 3,pairBits ([false],pairBits ([false],[true])))) ==
  SparseBits.rows (Compile.varKey boolID)
    (leRow (Aff.entry 3 false true) ((Aff.entry 3 false false).add (Aff.entry 3 false true)))
#guard Compile.clause boolID (.base 0 ∅) != Compile.clause boolID (.edge 0 1 oneQuery)
#guard Compile.clause boolID (.edge 1 0 oneQuery) != Compile.clause boolID (.edge 0 1 oneQuery)
#guard Compile.meanCell (pairBits (pairBits (Nat.bits 1,[false]),[true])) ==
  SparseBits.row (Compile.varKey boolID) (Aff.entry 1 false true)
end

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact

#guard Fill.reach (pairBits (Nat.bits 0,[]))
#guard !Fill.reach (pairBits (Nat.bits 3,[true,true]))
#guard Fill.reach (pairBits (Nat.bits 3,[false,true,false]))
#guard Fill.enough 2 (pairBits (Nat.bits 8,[false,false,false]))
#guard !Fill.enough 2 (pairBits (Nat.bits 9,[true,true,true]))
#guard Fill.enough 4 (pairBits (Nat.bits 15,[true,true]))
#guard (Polylog.Work.chooseScale 0 1).meshSize == 0
#guard (Polylog.Work.chooseScale 1 1).L == 1
#guard (Polylog.Work.chooseScale 5 2).J == 2
#guard ScaleInput.node (0 : Fin 1) == []
#guard ScaleInput.node (1 : Fin 3) == [true]
#guard ScaleInput.ticks (Nat.bits 15) (BinaryRational.encode (2/5)) == Nat.bits 6
#guard ScaleInput.ticks (Nat.bits 15) (BinaryRational.encode 0) == []
#guard ScaleInput.factors (pairBits ([],costWord (2/5) (1/3))) == Nat.bits 15
#guard ScaleInput.both (pairBits (Nat.bits 15,costWord (2/5) (1/3))) == Nat.bits 11
end

#print axioms Polylog.Exact.JointBits.numbered_find
#print axioms Polylog.Exact.JointBits.index_eq
#print axioms Polylog.Exact.JointBits.address_eq
#print axioms Polylog.Exact.JointBits.relocate_eq
#print axioms Polylog.Exact.JointBits.shiftRow_eq
#print axioms Polylog.Exact.JointBits.shiftRows_eq
#print axioms Polylog.Exact.JointBits.target_eq
#print axioms Polylog.Exact.JointBits.requests_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared.LP
private def indexID (b : Bool) := [b]

#guard JointBits.address (Nat.bits 1) (Nat.bits 1) == Nat.bits (slot 1 1)
#guard JointBits.address (Nat.bits 6) (Nat.bits 3) == Nat.bits (slot 6 3)
#guard JointBits.address (Nat.bits 9) (Nat.bits 17) == Nat.bits (slot 9 17)
#guard JointBits.relocate (Nat.bits 7) (Compile.varKey indexID (.mass 3)) ==
  Compile.varKey indexID (.mass (slot 7 3))
#guard JointBits.relocate (Nat.bits 0) (Compile.varKey indexID (.entry 1 true false)) ==
  Compile.varKey indexID (.entry (slot 0 1) true false)
#guard JointBits.shiftRow (pairBits (Nat.bits 3,SparseBits.row (Compile.varKey indexID)
      (Aff.entry 2 true false))) ==
  SparseBits.row (Compile.varKey indexID) (Aff.entry (slot 3 2) true false)
end

#print axioms Polylog.Exact.JointBits.point_eq
#print axioms Polylog.Exact.JointBits.metric_eq
#print axioms Polylog.Exact.JointBits.mul_eq
#print axioms Polylog.Exact.JointBits.scale_eq
#print axioms Polylog.Exact.JointBits.active_eq
#print axioms Polylog.Exact.JointBits.excessRow_eq
#print axioms Polylog.Exact.JointBits.feeCell_eq
#print axioms Polylog.Exact.JointBits.fees_eq
#print axioms Polylog.Exact.JointBits.unitCell_eq
#print axioms Polylog.Exact.JointBits.payLine_eq
#print axioms Polylog.Exact.JointBits.payment_eq
#print axioms Polylog.Exact.JointBits.cap_eq
#print axioms Polylog.Exact.JointBits.ceilingRow_eq
#print axioms Polylog.Exact.JointBits.headerRows_eq
#print axioms Polylog.Exact.JointBits.compareRows_eq
#print axioms Polylog.Exact.JointBits.component_eq
#print axioms Polylog.Exact.JointBits.names_eq
#print axioms Polylog.Exact.JointBits.piece_eq
#print axioms Polylog.Exact.JointBits.bundle_eq
#print axioms Polylog.Exact.JointBits.make_eq
#print axioms Polylog.Exact.JointBits.uniform_joint
#print axioms Polylog.Exact.JointBits.vector_eq
#print axioms Polylog.Exact.JointBits.combine_eq
#print axioms Polylog.Exact.JointBits.readBoth_eq
#print axioms Polylog.Exact.JointBits.saved_names
#print axioms Polylog.Exact.JointBits.uniform_saved
#print axioms Polylog.Exact.JointBits.unused
#print axioms Polylog.Exact.JointBits.unused_key
#print axioms Polylog.Exact.JointBits.missing_eq
#print axioms Polylog.Exact.JointBits.absent_key
#print axioms Polylog.Exact.JointBits.lastSlot_eq
#print axioms Polylog.Exact.JointBits.slackCell_eq
#print axioms Polylog.Exact.JointBits.slackList_eq
#print axioms Polylog.Exact.JointBits.pointCell_eq
#print axioms Polylog.Exact.JointBits.pointList_eq
#print axioms Polylog.Exact.JointBits.archived_eq
#print axioms Polylog.Exact.JointBits.axesWord_eq
#print axioms Polylog.Exact.JointBits.plan_eq
#print axioms Polylog.Exact.JointBits.history_spec
#print axioms Polylog.Exact.FlatNet.shift_emit
#print axioms Polylog.Exact.FlatNet.root_shift
#print axioms Polylog.Exact.FlatNet.shiftOne_eq
#print axioms Polylog.Exact.FlatNet.walk_eq_shift
#print axioms Polylog.Exact.FlatNet.next_eq
#print axioms Polylog.Exact.FlatNet.merge_eq
#print axioms Polylog.Exact.FlatNet.shared_tail
#print axioms Polylog.Exact.FlatNet.fresh_eq
#print axioms Polylog.Exact.FlatNet.resize_eq
#print axioms Polylog.Exact.FlatNet.domain_size
#print axioms Polylog.Exact.FlatNet.address_size
#print axioms Polylog.Exact.FlatNet.clause_size
#print axioms Polylog.Exact.FlatNet.chunk_size
#print axioms Polylog.Exact.FlatNet.push_eq
#print axioms Polylog.Exact.FlatNet.fold_eq
#print axioms Polylog.Exact.FlatNet.partial_eq
#print axioms Polylog.Exact.FlatNet.joins_le
#print axioms Polylog.Exact.FlatNet.payload_size
#print axioms Polylog.Exact.FlatNet.splice_size
#print axioms Polylog.Exact.FlatNet.dropped_size
#print axioms Polylog.Exact.FlatNet.allowance_eq
#print axioms Polylog.Exact.FlatNet.vertex_count
#print axioms Polylog.Exact.FlatNet.install_eq
#print axioms Polylog.Exact.FlatNet.commit_eq
#print axioms Polylog.Exact.FlatNet.repair_eq
#print axioms Polylog.Exact.FlatNet.respond_eq
#print axioms Polylog.Exact.FlatNet.uniform_attempt
#print axioms Polylog.Exact.JointBits.indexed
#print axioms Polylog.Exact.JointBits.batch_eq
#print axioms Polylog.Exact.JointBits.expandInput_eq
#print axioms Polylog.Exact.JointBits.series_eq
#print axioms Polylog.Exact.JointBits.uniform_batch
#print axioms Polylog.Exact.JointBits.short_larger
#print axioms Polylog.Exact.JointBits.larger_eq
#print axioms Polylog.Exact.JointBits.folded_max
#print axioms Polylog.Exact.JointBits.peak_eq
#print axioms Polylog.Exact.JointBits.max_le
#print axioms Polylog.Exact.JointBits.envelope_eq
#print axioms Polylog.Exact.JointBits.axis_eq
#print axioms Polylog.Exact.JointBits.contributionAt_eq
#print axioms Polylog.Exact.JointBits.maximum_eq
#print axioms Polylog.Exact.JointBits.project_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared.LP
private def jointRat (x : ℚ) := BinaryRational.encode x
private def jointID (b : Bool) := [b]
private def jointEdge := pairBits ([true],[false])

#guard JointBits.active (jointRat 0) (jointRat 0)
#guard JointBits.active (jointRat (1/8)) (jointRat (1/4))
#guard !(JointBits.active (jointRat (1/8)) (jointRat (251/1000)))
#guard JointBits.active (jointRat (-1/3)) (jointRat (-2/3))
#guard JointBits.cap (jointRat 3) (jointRat (1/4)) == jointRat (9/400)
#guard JointBits.excessRow (jointRat (1/8)) (jointRat (1/4)) jointEdge ==
  SparseBits.row (Compile.varKey jointID) ((Aff.entry 0 true false).sub (Aff.lit (3/8)))
#guard JointBits.excessRow (jointRat 0) (jointRat (1/100)) jointEdge == Compile.zeroRow
#guard JointBits.unitCell (pairBits ([],jointEdge)) == SparseBits.rows (Compile.varKey jointID)
  (leRow (Aff.lit 0) (Aff.entry 0 true false) ++ leRow (Aff.entry 0 true false) (Aff.lit 1))
#guard JointBits.compareCell (pairBits (pairBits (Nat.bits 7,jointRat 2),jointEdge)) ==
  SparseBits.rows (Compile.varKey jointID)
    (leRow (Aff.times 2 (Aff.entry 7 true false)) (Aff.entry 0 true false))
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared.LP Polylog.Fund.Packed

#guard JointBits.combine [] [] == [false]
#guard JointBits.combine [true] [true] == answerWord (store ([] : List Bool)
    (some ((fun _ => 1),(fun _ => 0))))
#guard JointBits.combine (Model.vectorCode (some [(1/3),-2,(1/3)]))
    (Model.vectorCode (some [1,0,1])) == answerWord (store [true,false,true]
    (some ((fun i => if i then 1/3 else -2),(fun i => if i then 1 else 0))))
#guard JointBits.combine [true] [true] == true :: pairBits ([],[])
#guard JointBits.larger (WordList.Fold.pack [] (BinaryRational.encode (-3/5)) (BinaryRational.encode (-2/5))) ==
  BinaryRational.encode (-2/5)
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact Polylog.Shared
private def flatID (b : Bool) := [b]
private def flatQ : Query Bool := ⟨{true},{false},by simp,by simp⟩
private def flatTree : Net Bool := .join .empty flatQ {true} .empty
private def flatNested : Net Bool := .join flatTree flatQ {false,true} flatTree
#guard FlatNet.resize (Compile.setKey flatID {false})
    (FlatNet.chunk flatID {true} flatNested) == FlatNet.chunk flatID {false} flatNested
#guard FlatNet.shiftOne (pairBits (Nat.bits 7,Compile.clause flatID (.base 0 ∅))) ==
  Compile.clause flatID (.base 7 ∅)
#guard FlatNet.shiftOne (pairBits (Nat.bits 5,Compile.clause flatID (.edge 2 3 flatQ))) ==
  Compile.clause flatID (.edge 7 8 flatQ)
#guard Compile.walk FlatNet.shiftOne (Nat.bits 3) (FlatNet.chunk flatID ∅ flatNested) ==
  Compile.listKey (Compile.clause flatID) (flatNested.emit ∅ 3 4)
#guard FlatNet.fresh [] == FlatNet.chunk flatID ∅ .empty
end

#print axioms Polylog.Exact.EpochBits.positivePart_eq
#print axioms Polylog.Exact.EpochBits.roundDown_eq
#print axioms Polylog.Exact.EpochBits.ratio_eq
#print axioms Polylog.Exact.EpochBits.delta_eq
#print axioms Polylog.Exact.EpochBits.mark_eq
#print axioms Polylog.Exact.EpochBits.first_le
#print axioms Polylog.Exact.EpochBits.hit
#print axioms Polylog.Exact.EpochBits.recent_index
#print axioms Polylog.Exact.EpochBits.recentWord_eq
#print axioms Polylog.Exact.EpochBits.tick_eq
#print axioms Polylog.Exact.EpochBits.beginAt_eq
#print axioms Polylog.Exact.EpochBits.start_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
private def epochRat (q : ℚ) := BinaryRational.encode q
#guard EpochBits.roundDown (epochRat (-5/2)) == []
#guard EpochBits.roundDown (epochRat (1/3)) == []
#guard EpochBits.roundDown (epochRat (7/2)) == Nat.bits 3
#guard EpochBits.mark (epochRat 1) (epochRat 100) (epochRat (5/2))
    (epochRat 1) == Nat.bits 3
#guard EpochBits.mark (epochRat 0) (epochRat 0) (epochRat 10) (epochRat 4) == []
#guard EpochBits.delta (epochRat 1) (epochRat 1) (epochRat 0) == epochRat 0
end

#print axioms Polylog.Exact.TrackBits.step_eq
#print axioms Polylog.Exact.TrackBits.prefix_bound
#print axioms Polylog.Exact.TrackBits.filtered
#print axioms Polylog.Exact.TrackBits.recover_list
#print axioms Polylog.Exact.TrackBits.filter_univ
#print axioms Polylog.Exact.TrackBits.recover_eq
#print axioms Polylog.Exact.TrackBits.readObs_eq
#print axioms Polylog.Exact.TrackBits.buffer_entries
#print axioms Polylog.Exact.TrackBits.bufferStart_eq
#print axioms Polylog.Exact.TrackBits.restrictVector_eq
#print axioms Polylog.Exact.TrackBits.restrictClock_eq
#print axioms Polylog.Exact.TrackBits.score_eq
#print axioms Polylog.Exact.TrackBits.activeScore_eq
#print axioms Polylog.Exact.TrackBits.observe_eq
#print axioms Polylog.Exact.TrackBits.zip_same
#print axioms Polylog.Exact.TrackBits.observations_eq
#print axioms Polylog.Exact.TrackBits.cutoff_eq
#print axioms Polylog.Exact.TrackBits.number_range
#print axioms Polylog.Exact.TrackBits.atLeast_range
#print axioms Polylog.Exact.TrackBits.slice_eq
#print axioms Polylog.Exact.TrackBits.scaled_eq
#print axioms Polylog.Exact.TrackBits.threshold_eq
#print axioms Polylog.Exact.TrackBits.makeParams_eq
#print axioms Polylog.Exact.TrackBits.trimSeq_eq
#print axioms Polylog.Exact.TrackBits.trimAnswers_eq
#print axioms Polylog.Exact.TrackBits.trimSaved_eq
#print axioms Polylog.Exact.TrackBits.annotate_eq
#print axioms Polylog.Exact.TrackBits.uniform_trim

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
open WordList.Fold
#guard TrackBits.threshold (Nat.bits 0) == Nat.bits 1
#guard TrackBits.threshold (Nat.bits 1) == Nat.bits 1
#guard TrackBits.threshold (Nat.bits 16) == Nat.bits 1
#guard TrackBits.threshold (Nat.bits 17) == Nat.bits 2
#guard TrackBits.threshold (Nat.bits 257) == Nat.bits 17
#guard TrackBits.makeParams (TrackBits.rawParams 0 0 0) == TrackBits.settings 1 0 0
#guard TrackBits.makeParams (TrackBits.rawParams 81 (3/7) 8) == TrackBits.settings 6 (3/7) 8
#guard TrackBits.sliceCell (pack (Nat.bits 2) [false] (Nat.bits 1)) == []
#guard TrackBits.sliceCell (pack (Nat.bits 2) [true] (Nat.bits 2)) == WordList.cons [true] []
#guard TrackBits.sliceCell (pack [] [] []) == WordList.cons [] []
#guard TrackBits.moveOne (pack [] [true] (pairBits ([false,true],[]))) == pairBits ([true],[])
#guard TrackBits.moveOne (pack [] [false] (pairBits ([true],[]))) ==
  pairBits ([],WordList.cons [false] [])
end

#print axioms Polylog.Exact.MarkBits.found_at
#print axioms Polylog.Exact.MarkBits.jump_iff
#print axioms Polylog.Exact.MarkBits.rise_iff
#print axioms Polylog.Exact.MarkBits.hit_zero
#print axioms Polylog.Exact.MarkBits.marked_iff
#print axioms Polylog.Exact.MarkBits.new_mark
#print axioms Polylog.Exact.MarkBits.changes_iff
#print axioms Polylog.Exact.MarkBits.ticks_inside
#print axioms Polylog.Exact.MarkBits.ticks
#print axioms Polylog.Exact.MarkBits.sorted_hits
#print axioms Polylog.Exact.MarkBits.rowSum_eq
#print axioms Polylog.Exact.MarkBits.limit_eq
#print axioms Polylog.Exact.MarkBits.above_eq
#print axioms Polylog.Exact.MarkBits.readTime_eq
#print axioms Polylog.Exact.MarkBits.probe_eq
#print axioms Polylog.Exact.MarkBits.find_eq
#print axioms Polylog.Exact.MarkBits.timeWord_eq
#print axioms Polylog.Exact.MarkBits.earliest_eq
#print axioms Polylog.Exact.MarkBits.earliest_list
#print axioms Polylog.Exact.MarkBits.flat_filter
#print axioms Polylog.Exact.MarkBits.filter_eq
#print axioms Polylog.Exact.MarkBits.inside_eq
#print axioms Polylog.Exact.MarkBits.final_index
#print axioms Polylog.Exact.MarkBits.schedule_eq
#print axioms Polylog.Exact.MarkBits.prepare_eq
#print axioms Polylog.Exact.MarkBits.sample_eq
#print axioms Polylog.Exact.MarkBits.run_eq
#print axioms Polylog.Exact.MarkBits.old_path
#print axioms Polylog.Exact.MarkBits.columns_nodup
#print axioms Polylog.Exact.MarkBits.columns_eq
#print axioms Polylog.Exact.MarkBits.compact_eq
#print axioms Polylog.Exact.MarkBits.byTime_iff
#print axioms Polylog.Exact.MarkBits.prefix_set
#print axioms Polylog.Exact.MarkBits.flag_eq
#print axioms Polylog.Exact.MarkBits.flags_eq
#print axioms Polylog.Exact.MarkBits.marked_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
open WordList.Fold
private def markRat (q : ℚ) := BinaryRational.encode q
#guard MarkBits.above (markRat 0) (markRat 0) == false
#guard MarkBits.above (markRat 1) (markRat (10001/10000)) == true
#guard MarkBits.above (markRat (10001/10000)) (markRat 1) == false
#guard MarkBits.limit (markRat 0) (markRat 7) == markRat 0
#guard MarkBits.limit (markRat 4) (markRat 5) == markRat (1/100)
#guard MarkBits.timeWord none != MarkBits.timeWord (some 0)
#guard MarkBits.flag (pack [] [true] (MarkBits.timeWord none)) == []
#guard MarkBits.flag (pack [] [true] (MarkBits.timeWord (some 0))) == WordList.cons [true] []
#guard MarkBits.flag (pack (Nat.bits 7) [false] (MarkBits.timeWord (some 8))) == []
#guard MarkBits.flag (pack (Nat.bits 8) [false] (MarkBits.timeWord (some 8))) == WordList.cons [false] []
private def markGraph (i : ℕ) (_ : Unit × Unit) : ℚ := if i = 1 ∨ i = 3 then 2 else 1
#guard MarkBits.crossing {()} markGraph 0 0 3 () == some 1
#guard MarkBits.crossing {()} markGraph 1 100 3 () == none
#guard MarkBits.crossing {()} markGraph 1 99 0 () == none
#guard MarkBits.crossing (∅ : Finset Unit) markGraph 0 0 3 () == none
end

#print axioms Polylog.Exact.LevelBits.zeros
#print axioms Polylog.Exact.LevelBits.firstPoint_eq
#print axioms Polylog.Exact.LevelBits.present
#print axioms Polylog.Exact.LevelBits.initial_eq
#print axioms Polylog.Exact.LevelBits.finalWord_eq
#print axioms Polylog.Exact.LevelBits.points_eq
#print axioms Polylog.Exact.LevelBits.live_eq
#print axioms Polylog.Exact.LevelBits.keys_eq
#print axioms Polylog.Exact.LevelBits.roster_eq
#print axioms Polylog.Exact.LevelBits.baseline_eq
#print axioms Polylog.Exact.LevelBits.layout_eq
#print axioms Polylog.Exact.LevelBits.arrange_eq
#print axioms Polylog.Exact.LevelBits.shared_eq
#print axioms Polylog.Exact.LevelBits.snapshots_eq
#print axioms Polylog.Exact.LevelBits.movement_eq
#print axioms Polylog.Exact.LevelBits.data_eq
#print axioms Polylog.Exact.LevelBits.optional_eq
#print axioms Polylog.Exact.LevelBits.publish_eq
#print axioms Polylog.Exact.LevelBits.finish_eq
#print axioms Polylog.Exact.LevelBits.uniform_level
#print axioms Polylog.Exact.LevelBits.sublist_length
#print axioms Polylog.Exact.LevelBits.endpoints_length
#print axioms Polylog.Exact.LevelBits.ticks_length
#print axioms Polylog.Exact.LevelBits.compact_length
#print axioms Polylog.Exact.LevelBits.path_length
#print axioms Polylog.Exact.LevelBits.freeze_length
#print axioms Polylog.Exact.LevelBits.published_length
#print axioms Polylog.Exact.LevelBits.index_length
#print axioms Polylog.Exact.LevelBits.hits_length
#print axioms Polylog.Exact.LevelBits.input_height
#print axioms Polylog.Exact.LevelBits.member_length
#print axioms Polylog.Exact.LevelBits.graph_vertices
#print axioms Polylog.Exact.LevelBits.graph_height
#print axioms Polylog.Exact.LevelBits.reached_paths
#print axioms Polylog.Exact.LevelBits.uniform_reached
#print axioms Polylog.Exact.LevelBits.reached_length

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
private def datum (x : ℕ) := (x+5).bits
#guard LevelBits.initial (Compile.listKey datum (List.range 1)) == datum 0
#guard LevelBits.finalWord (Compile.listKey datum (List.range 1)) == datum 0
#guard LevelBits.finalWord (Compile.listKey datum (List.range 7)) == datum 6
#guard LevelBits.firstPoint (pairBits ([],[false])) == []
#guard LevelBits.firstPoint (pairBits ([],[true] ++ pairBits ([],[]))) == []
#guard LevelBits.firstPoint (pairBits (WordList.encode [[true],[false],[]],[false])) ==
  RationalArray.encode [0,0,0]
#guard LevelBits.firstPoint (pairBits (WordList.encode [[true],[false]],
    true :: pairBits (RationalArray.encode [(1/3),-2],RationalArray.encode [0,99]))) ==
  RationalArray.encode [(1/3),-2]
#guard (Compile.listKey datum [0,0]).length == 2*(Compile.listKey datum [0]).length
#guard (Compile.listKey datum [0,1,3,3]).length ≤ 3*(Compile.listKey datum [0,1,2,3]).length
end

#print axioms Polylog.Exact.EventBits.triple_injective
#print axioms Polylog.Exact.EventBits.digit_injective
#print axioms Polylog.Exact.EventBits.list_injective
#print axioms Polylog.Exact.EventBits.owner_injective
#print axioms Polylog.Exact.EventBits.suffix_eq
#print axioms Polylog.Exact.EventBits.latest_eq
#print axioms Polylog.Exact.EventBits.readLatest_eq
#print axioms Polylog.Exact.EventBits.number_list
#print axioms Polylog.Exact.EventBits.eligible_eq
#print axioms Polylog.Exact.EventBits.drop_eq
#print axioms Polylog.Exact.EventBits.past_eq
#print axioms Polylog.Exact.EventBits.read_eq
#print axioms Polylog.Exact.EventBits.address_eq
#print axioms Polylog.Exact.EventBits.label_eq
#print axioms Polylog.Exact.EventBits.restore_eq
#print axioms Polylog.Exact.EventBits.fill_eq
#print axioms Polylog.Exact.EventBits.horizon_eq
#print axioms Polylog.Exact.EventBits.materialize_eq
#print axioms Polylog.Exact.EventBits.expand_eq
#print axioms Polylog.Exact.EventBits.reached_eq
#print axioms Polylog.Exact.EventBits.uniform_logged
#print axioms Polylog.Exact.EventBits.depth_cost
#print axioms Polylog.Exact.EventBits.depth_limit
#print axioms Polylog.Exact.EventBits.field_limit
#print axioms Polylog.Exact.EventBits.digits_size
#print axioms Polylog.Exact.EventBits.route_size
#print axioms Polylog.Exact.EventBits.owner_size
#print axioms Polylog.Exact.EventBits.keys_size
#print axioms Polylog.Exact.EventBits.journal_size

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
open Polylog.Work
#guard EventBits.owner none != EventBits.owner (some ([],0,0,0))
#guard EventBits.address (EventBits.group [] 0 0) (Nat.bits 0) ==
  EventBits.owner (some ([],0,0,0))
#guard EventBits.address (EventBits.group [Digit.old 3 2 1] 8 9) (Nat.bits 13) ==
  EventBits.owner (some ([Digit.old 3 2 1],8,9,13))
#guard EventBits.owner (some ([Digit.old 0 0 0],1,2,3)) !=
  EventBits.owner (some ([Digit.window 0 0 0 2 0 0],1,2,3))
#guard EventBits.elapsed (Nat.bits 0) (Nat.bits 0) == Nat.bits 0
#guard EventBits.elapsed (Nat.bits 9) (Nat.bits 4) == Nat.bits 5
#guard EventBits.elapsed (Nat.bits 9) (Nat.bits 11) == Nat.bits 0
#guard EventBits.suffix Nat.bits .empty == []
end

#print axioms Polylog.Exact.SupplyBits.cut_eq
#print axioms Polylog.Exact.SupplyBits.row_eq
#print axioms Polylog.Exact.SupplyBits.domainAt_eq
#print axioms Polylog.Exact.SupplyBits.domains_eq
#print axioms Polylog.Exact.SupplyBits.stampIndex_eq
#print axioms Polylog.Exact.SupplyBits.scan_eq
#print axioms Polylog.Exact.SupplyBits.firstData_eq
#print axioms Polylog.Exact.SupplyBits.firstDomain_eq
#print axioms Polylog.Exact.SupplyBits.tune_eq
#print axioms Polylog.Exact.SupplyBits.basis_eq
#print axioms Polylog.Exact.SupplyBits.prepare_eq
#print axioms Polylog.Exact.SupplyBits.uniform_supplied

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
#guard SupplyBits.tune (TrackBits.rawParams 0 7 11) (Nat.bits 1) ==
  TrackBits.rawParams 0 (1/12) 11
#guard SupplyBits.tune (TrackBits.rawParams 81 (1/7) 5) (Nat.bits 4) ==
  TrackBits.rawParams 81 (1/48) 5
#guard SupplyBits.tune (TrackBits.rawParams 5 0 0) (Nat.bits 0) ==
  TrackBits.rawParams 5 0 0
#guard SupplyBits.fee (TrackBits.rawParams 0 0 0) == BinaryRational.encode 0
#guard SupplyBits.fee (TrackBits.rawParams 3 (1/4096) 7) == BinaryRational.encode 1
#guard SupplyBits.fee (TrackBits.rawParams 3 (1/3) 2) == BinaryRational.encode (4096/3)
end

#print axioms Polylog.Exact.ProbeBits.leQ_eq
#print axioms Polylog.Exact.ProbeBits.sieve_eq
#print axioms Polylog.Exact.ProbeBits.sort_filter
#print axioms Polylog.Exact.ProbeBits.sieve_set
#print axioms Polylog.Exact.ProbeBits.distance_eq
#print axioms Polylog.Exact.ProbeBits.ball_eq
#print axioms Polylog.Exact.ProbeBits.qualifies_eq
#print axioms Polylog.Exact.ProbeBits.clearOf_eq
#print axioms Polylog.Exact.ProbeBits.push_eq
#print axioms Polylog.Exact.ProbeBits.scale_bound
#print axioms Polylog.Exact.ProbeBits.collectGreedy_eq
#print axioms Polylog.Exact.ProbeBits.allow_eq
#print axioms Polylog.Exact.ProbeBits.fold_eq
#print axioms Polylog.Exact.ProbeBits.pack_order
#print axioms Polylog.Exact.ProbeBits.canonical
#print axioms Polylog.Exact.ProbeBits.centers_eq
#print axioms Polylog.Exact.ProbeBits.locate_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
open Polylog.Anchor
#guard ProbeBits.leQ (BinaryRational.encode (3/7)) (BinaryRational.encode (3/7))
#guard !(ProbeBits.leQ (BinaryRational.encode (-1/9)) (BinaryRational.encode (-1/3)))
#guard ProbeBits.leQ (BinaryRational.encode (-1/5)) (BinaryRational.encode 0)
#guard greedyPack (fun (u v : ℕ) => if u = v then 0 else 2) 2 (fun _ => true) [0,1] == [0]
#guard greedyPack (fun (u v : ℕ) => if u = v then 0 else 2) 1 (fun _ => true) [0,1] == [1,0]
#guard greedyPack (fun (u _ : ℕ) => if u = 0 then 2 else 1) 1 (fun _ => true) [0,1] == [1,0]
#guard greedyPack (fun (_ _ : ℕ) => 0) 0 (fun _ => false) [1,1,1] == []
#guard greedyPack (fun (_ _ : ℕ) => 0) 0 (fun _ => true) [] == []
end

#print axioms Polylog.Exact.QueryBits.sum_walk
#print axioms Polylog.Exact.QueryBits.average_eq
#print axioms Polylog.Exact.QueryBits.rowAvg_eq
#print axioms Polylog.Exact.QueryBits.mean_eq
#print axioms Polylog.Exact.QueryBits.small_eq
#print axioms Polylog.Exact.QueryBits.val_filter
#print axioms Polylog.Exact.QueryBits.cross_filter
#print axioms Polylog.Exact.QueryBits.ordered
#print axioms Polylog.Exact.QueryBits.rowsOf_eq
#print axioms Polylog.Exact.QueryBits.eligible_eq
#print axioms Polylog.Exact.QueryBits.publish_eq
#print axioms Polylog.Exact.QueryBits.templates_eq
#print axioms Polylog.Exact.QueryBits.prepareLevel_eq
#print axioms Polylog.Exact.QueryBits.uniform_queries

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
#guard QueryBits.emit (pairBits ([],pairBits (pairBits ([true],[]),pairBits ([false],[true])))) ==
  pairBits (pairBits ([true],[false]),pairBits ([],[true]))
#guard QueryBits.emit (pairBits ([true],pairBits (pairBits ([],[]),pairBits ([],[])))) ==
  pairBits (pairBits ([],[]),pairBits ([],[]))
#guard Polylog.Shared.mean ({1,3} : Finset ℕ) {0,2} (fun x y => (x:ℚ) + 2*y) == 4
#guard Polylog.Shared.mean (∅ : Finset ℕ) {1} (fun _ _ => 5) == 0
#guard Polylog.Shared.mean ({2} : Finset ℕ) ∅ (fun _ _ => -7) == 0
#guard Polylog.Shared.mean ({3} : Finset ℕ) {0} (fun _ _ => 7/10) == 7/10
#guard ProbeBits.leQ (BinaryRational.encode (7/10))
  (BinaryRational.encode (Polylog.Shared.mean ({1,2} : Finset ℕ) {0} (fun x _ => (x:ℚ)-4/5)))
#guard ProbeBits.leQ (BinaryRational.encode (Polylog.Shared.avg ({0,1} : Finset ℕ)
  (fun x => (x:ℚ)+3))) (BinaryRational.encode (7/2))
end

#print axioms Polylog.Exact.FeeBits.charge_eq
#print axioms Polylog.Exact.FeeBits.price_eq
#print axioms Polylog.Exact.FeeBits.costly_eq
#print axioms Polylog.Exact.FeeBits.readCost_eq
#print axioms Polylog.Exact.FeeBits.fromPath_eq
#print axioms Polylog.Exact.FeeBits.header_eq
#print axioms Polylog.Exact.FeeBits.joint_prefix
#print axioms Polylog.Exact.FeeBits.matrices_eq
#print axioms Polylog.Exact.FeeBits.prior_eq
#print axioms Polylog.Exact.FeeBits.absent_set
#print axioms Polylog.Exact.FeeBits.selectRows_eq
#print axioms Polylog.Exact.FeeBits.domain_eq
#print axioms Polylog.Exact.FeeBits.allDomains_eq
#print axioms Polylog.Exact.FeeBits.fixed_eq
#print axioms Polylog.Exact.FeeBits.prepare_eq
#print axioms Polylog.Exact.FeeBits.path_eq
#print axioms Polylog.Exact.FeeBits.child_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
#guard FeeBits.charge (BinaryRational.encode 1) (BinaryRational.encode 2)
  (BinaryRational.encode 4) == BinaryRational.encode 1
#guard FeeBits.charge (BinaryRational.encode 1) (BinaryRational.encode 2)
  (BinaryRational.encode 3) == BinaryRational.encode 0
#guard FeeBits.charge (BinaryRational.encode 1) (BinaryRational.encode (201/100))
  (BinaryRational.encode 5) == BinaryRational.encode 0
#guard FeeBits.charge (BinaryRational.encode (-1)) (BinaryRational.encode (-2))
  (BinaryRational.encode (-1)) == BinaryRational.encode 2
#guard Polylog.Shared.marks ({0,1} : Finset ℕ) 1 2 (fun _ _ => 2)
  (fun _ _ => 4) == ∅
#guard Polylog.Shared.marks ({0,1} : Finset ℕ) 1 2 (fun _ _ => 2)
  (fun x _ => 4+(x:ℚ)/100) == {1}
#guard Polylog.Shared.marks (∅ : Finset ℕ) 0 0 (fun _ _ => 0)
  (fun _ _ => 1) == ∅
end

#print axioms Polylog.Exact.OldBits.packed_bits
#print axioms Polylog.Exact.OldBits.toMask_list
#print axioms Polylog.Exact.OldBits.toMask_eq
#print axioms Polylog.Exact.OldBits.toMask_union
#print axioms Polylog.Exact.OldBits.remask_eq
#print axioms Polylog.Exact.OldBits.buffer_eq
#print axioms Polylog.Exact.OldBits.rebind_eq
#print axioms Polylog.Exact.OldBits.equal_size
#print axioms Polylog.Exact.OldBits.suffix_size
#print axioms Polylog.Exact.OldBits.suffix_exact
#print axioms Polylog.Exact.OldBits.restrict_size
#print axioms Polylog.Exact.OldBits.epoch_size
#print axioms Polylog.Exact.OldBits.fromView_eq
#print axioms Polylog.Exact.OldBits.child_size
#print axioms Polylog.Exact.OldBits.materialize_eq
#print axioms Polylog.Exact.OldBits.uniform_old

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Fund.Packed
#guard mask ({1,3} : Finset (Fin 4)) == [false,true,false,true]
#guard mask (∅ : Finset (Fin 0)) == []
#guard mask (({0,1} : Finset (Fin 3)) ∪ {1,2}) == [true,true,true]
#guard mask (({0,1} : Finset (Fin 3)) ∩ {1,2}) == [false,true,false]
#guard (pairBits (mask ({1} : Finset (Fin 2)),[false,true])).length ==
  (pairBits (mask (∅ : Finset (Fin 2)),[false,true])).length
#guard discardPrefix (pairBits (mask ({0} : Finset (Fin 1)),[true,false])) == [true,false]
end

#print axioms Polylog.Fund.Front.failure_scan
#print axioms Polylog.Fund.Front.expand_answer
#print axioms Polylog.Fund.Front.step_answer
#print axioms Polylog.Fund.Front.cost_pos
#print axioms Polylog.Fund.Front.expand_cost
#print axioms Polylog.Fund.Front.step_left
#print axioms Polylog.Fund.Front.pending_le
#print axioms Polylog.Fund.Front.advance
#print axioms Polylog.Fund.Front.finish
#print axioms Polylog.Fund.Front.expand_valid
#print axioms Polylog.Fund.Front.step_valid
#print axioms Polylog.Fund.Front.advance_valid
#print axioms Polylog.Fund.Front.start_valid
#print axioms Polylog.Fund.Front.start_left
#print axioms Polylog.Fund.Front.start_answer
#print axioms Polylog.Fund.Front.sweep
#print axioms Polylog.Fund.Front.sweep_prefix
#print axioms Polylog.Fund.Front.restore_eq
#print axioms Polylog.Fund.Front.load_eq
#print axioms Polylog.Fund.Front.stack_eq
#print axioms Polylog.Fund.Front.address_size
#print axioms Polylog.Fund.Front.pop_eq
#print axioms Polylog.Fund.Front.run_eq
#print axioms Polylog.Fund.Front.run_result
#print axioms Polylog.Fund.Front.trace_result
#print axioms Polylog.Fund.Front.trace_prefix

section
open Polylog Polylog.Fund
private def frontTestPlan : Plan ℕ :=
  ⟨⟨{0,1},fun _ _ => 0,fun _ _ => 0,fun _ _ => False,fun _ _ => le_rfl,fun _ _ => le_rfl⟩,
    0,2,1,le_rfl⟩
private def frontTestRoot (n : ℕ) (s : Finset ℕ) : Request ℕ :=
  ⟨n,1,s,(fun x y => if x = y then 0 else 1),1⟩
private def frontTestRead : Fund.Reader ℕ ℕ := fun a _ => .error (a.length + 7)
private def frontTestCode (k fuel : ℕ) (s : Finset ℕ) : ℕ :=
  match Front.run frontTestPlan frontTestRead (frontTestRoot k s) fuel with
  | .error e => e.reason
  | .ok xs => xs.length
#guard frontTestCode 2 0 {0,1} == 1
#guard frontTestCode 0 1 {0,1} == 0
#guard frontTestCode 1 1 ∅ == 0
#guard frontTestCode 1 1 {0} == 0
#guard frontTestCode 2 1 {0,1} == 7
#guard frontTestCode 2 8 {0,1} == 7
#guard Front.failure (scan 0 (fun i : ℕ => if i = 0 then .ok 4 else .error i) [0,5,4]) == some 5
#guard Front.failure (scan 0 (fun i : ℕ => if i = 0 then .ok 4 else .error i) [0,0]) == none
end

#print axioms Polylog.Exact.WindowBits.product_head
#print axioms Polylog.Exact.WindowBits.one_block
#print axioms Polylog.Exact.WindowBits.slice_sublist
#print axioms Polylog.Exact.WindowBits.axes_sublist
#print axioms Polylog.Exact.WindowBits.slice_size
#print axioms Polylog.Exact.WindowBits.targets_eq
#print axioms Polylog.Exact.WindowBits.project_eq
#print axioms Polylog.Exact.WindowBits.emit_eq
#print axioms Polylog.Exact.WindowBits.rows_eq
#print axioms Polylog.Exact.WindowBits.errorWord_eq
#print axioms Polylog.Exact.WindowBits.card_list
#print axioms Polylog.Exact.WindowBits.pair_count
#print axioms Polylog.Exact.WindowBits.err_eq
#print axioms Polylog.Exact.WindowBits.publish_eq
#print axioms Polylog.Exact.WindowBits.unpack_eq
#print axioms Polylog.Exact.WindowBits.window_domain
#print axioms Polylog.Exact.WindowBits.fromView_eq
#print axioms Polylog.Exact.WindowBits.materialize_eq
#print axioms Polylog.Exact.WindowBits.uniform_window

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact
#guard WindowBits.liftKey (pairBits ([true],pairBits ([false],[]))) ==
  pairBits ([false],pairBits ([true],[]))
#guard WindowBits.liftKey (pairBits ([],pairBits ([],[true]))) ==
  pairBits ([],pairBits ([],[true]))
#guard WindowBits.errorWord (BinaryRational.encode 2) (BinaryRational.encode 3)
  (BinaryRational.encode 4) == BinaryRational.encode 3
#guard WindowBits.errorWord (BinaryRational.encode 2) (BinaryRational.encode 0)
  (BinaryRational.encode 4) == BinaryRational.encode 0
#guard WindowBits.errorWord (BinaryRational.encode 3) (BinaryRational.encode 2)
  (BinaryRational.encode 0) == BinaryRational.encode 0
#guard WindowBits.sliceAxes ((0,1) : Fin 2 × Fin 2) ==
  [(0,(0,1),0),(0,(0,1),1),(1,(0,1),0),(1,(0,1),1)]
end

#print axioms Polylog.Fund.Bare.collect_eq
#print axioms Polylog.Fund.Bare.buffer_length
#print axioms Polylog.Fund.Bare.fetch_fold
#print axioms Polylog.Fund.Bare.table_eq
#print axioms Polylog.Fund.Bare.rounds_eq
#print axioms Polylog.Fund.Bare.turn_eq
#print axioms Polylog.Fund.Bare.paint_spec
#print axioms Polylog.Fund.Bare.colors_eq
#print axioms Polylog.Fund.Bare.pick_eq
#print axioms Polylog.Fund.Bare.node_eq
#print axioms Polylog.Fund.Bare.run_eq
#print axioms Polylog.Fund.Bare.extract_eq

section
open Polylog Polylog.Fund
private def bareTestJob (i : ℕ) : Bare.Job ℕ := fun t =>
  (fun _ => t.entries 0,⟨fun x => t.entries x + i,t.payments⟩)
private def bareTest (l : List ℕ) := Bare.collect bareTestJob l Ledger.start
#guard (bareTest []).1 3 0 == 0
#guard (bareTest [3,0,3,2]).1 3 0 == 0
#guard (bareTest [3,0,3,2]).1 0 0 == 3
#guard (bareTest [3,0,3,2]).1 2 0 == 6
#guard (bareTest [3,0,3,2]).2.entries 0 == 8
#guard (bareTest [3,0,3,2]).1 4 0 == 0
private def bareTestBuffer := [3,0,3,2].foldl (Bare.push bareTestJob) ([],Ledger.start)
#guard bareTestBuffer.1.length == 4
#guard (Bare.fetch bareTestBuffer).1 3 0 == 0
#guard (Bare.fetch bareTestBuffer).1 2 0 == 6
#guard (Bare.fetch bareTestBuffer).2.entries 0 == 8
end

#print axioms Polylog.Exact.SizeBits.pair_size
#print axioms Polylog.Exact.SizeBits.pack_size
#print axioms Polylog.Exact.SizeBits.tag_size
#print axioms Polylog.Exact.SizeBits.window_tag_size
#print axioms Polylog.Exact.SizeBits.parent_size
#print axioms Polylog.Exact.SizeBits.old_size
#print axioms Polylog.Exact.SizeBits.window_size
#print axioms Polylog.Exact.SizeBits.quota_size
#print axioms Polylog.Exact.SizeBits.level_size
#print axioms Polylog.Exact.SizeBits.config_size
#print axioms Polylog.Exact.SizeBits.query_size
#print axioms Polylog.Exact.SizeBits.window_input_size
#print axioms Polylog.Exact.PadBits.light_indices
#print axioms Polylog.Exact.PadBits.light_order
#print axioms Polylog.Exact.PadBits.light_size
#print axioms Polylog.Exact.PadBits.read_row
#print axioms Polylog.Exact.PadBits.read_at
#print axioms Polylog.Exact.PadBits.table_row
#print axioms Polylog.Exact.PadBits.assemble_eq
#print axioms Polylog.Exact.IssueBits.numbers
#print axioms Polylog.Exact.IssueBits.rank_blocks
#print axioms Polylog.Exact.IssueBits.window_blocks
#print axioms Polylog.Exact.IssueBits.grouped
#print axioms Polylog.Exact.IssueBits.order_rows
#print axioms Polylog.Exact.IssueBits.tickets_at
#print axioms Polylog.Exact.StripBits.inside_iff
#print axioms Polylog.Exact.StripBits.contains_eq
#print axioms Polylog.Exact.StripBits.rowAt_eq
#print axioms Polylog.Exact.StripBits.rows_eq
#print axioms Polylog.Exact.StripBits.cheap_eq
#print axioms Polylog.Exact.StripBits.cheap_rows
#print axioms Polylog.Exact.StripBits.subset_eq
#print axioms Polylog.Exact.StripBits.produce_eq

section
open Polylog.Exact.SizeBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold

#guard tagLimit 0 == 2
#guard tagLimit 2 == 32
#guard (pack [] [true] [false, true]).length == packLimit 0 1 2
#guard (pairBits ([true, false], [])).length == pairLimit 2 0
end
section
open Polylog.Exact.PadBits

#guard lightRows (∅ : Finset ℕ) (fun _ => 0) 1 3 2 0 == [∅,∅,∅]
#guard lightRows ({0} : Finset ℕ) (fun _ => 1/8) 1 2 1 4 == [{0},∅]
#guard lightRows ({0} : Finset ℕ) (fun _ => 1/8) 1 2 1 3 == [∅]
#guard lightRows ({0} : Finset ℕ) (fun _ => 1/8+3) 1 2 1 4 == [{0},{0}]
#guard lightRows ({0} : Finset ℕ) (fun _ => 0) 1 0 0 0 == []
end
section
open Polylog.Exact.IssueBits Polylog.Fund

#guard decide (serial 3 2 4 0 = [])
#guard decide (serial 3 2 4 2 = [Ticket.window 3 2 4 0,Ticket.window 3 2 4 1])
end
section
open Polylog.Exact.StripBits

#guard inside 1 0 (5/48)
#guard inside 1 0 (19/48)
#guard !inside 1 0 (4/48)
#guard !inside 1 0 (20/48)
#guard inside 2 0 (24/96) && inside 2 1 (24/96)
#guard !inside 1 0 (-1)
end

#print axioms Polylog.Exact.SlotBits.limit
#print axioms Polylog.Exact.SlotBits.fromGraph_eq
#print axioms Polylog.Exact.OppBits.grouped
#print axioms Polylog.Exact.OppBits.matching_eq
#print axioms Polylog.Exact.OppBits.occurs
#print axioms Polylog.Exact.OppBits.read_eq
#print axioms Polylog.Exact.OppBits.rank_eq
#print axioms Polylog.Exact.EmitBits.code_injective
#print axioms Polylog.Exact.EmitBits.issue_eq
#print axioms Polylog.Exact.EmitBits.windows_eq
#print axioms Polylog.Exact.EmitBits.level_eq
#print axioms Polylog.Exact.EmitBits.extract_names
#print axioms Polylog.Exact.EmitBits.fromTemplates_eq
#print axioms Polylog.Exact.BindBits.resolve_eq
#print axioms Polylog.Exact.BindBits.key_eq
#print axioms Polylog.Exact.BindBits.attach_eq
#print axioms Polylog.Exact.BindBits.light_eq
#print axioms Polylog.Exact.BindBits.fromView_eq
#print axioms Polylog.Exact.BindBits.tag_eq
#print axioms Polylog.Exact.BindBits.dispatch_old
#print axioms Polylog.Exact.BindBits.dispatch_window
#print axioms Polylog.Exact.BindBits.uniform_child

section
open Polylog Polylog.Work
#guard (chooseScale 0 1).P == 0
#guard (chooseScale 1 1).H == 2
#guard (chooseScale 1 1).P == 800
#guard (chooseScale 1 1).P - 8*(chooseScale 1 1).H == 784
#guard (chooseScale 2 2).P == 1600
end
section
open Polylog.Exact.OppBits

#guard matching [(3,5),(3,2),(4,5),(4,8)] 4 == [5,8]
#guard (matching [(3,2),(4,8)] 4).idxOf 8 == 0
#guard matching [(3,5),(3,2),(4,5),(4,8)] 1 == []
end
section
open Polylog.Exact.EmitBits Polylog.Fund

#guard code (Ticket.old (V := Fin 2) 0) == [false]
#guard (code (Ticket.window 0 (0 : Fin 2) 0 0)).head? == some true
#guard code (Ticket.window 3 (0 : Fin 2) 1 4) != code (Ticket.window 3 (1 : Fin 2) 1 4)
#guard code (Ticket.window 3 (0 : Fin 2) 1 4) != code (Ticket.window 3 (0 : Fin 2) 4 1)
end
section
open Polylog.Exact.BindBits Polylog.Exact.EmitBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard fields (wrap [false] [true] [] [false]) == pairBits ([true],pairBits ([],[false]))
#guard fields (wrap [] [] [] []) == pairBits ([],pairBits ([],[]))
#guard key (WordList.Fold.pack [true] (WordList.encode [[true],[false]])
  (pairBits (Nat.bits 1,[]))) == pairBits ([true],[false])
end

#print axioms Polylog.Exact.PageBits.prepared_level
#print axioms Polylog.Exact.PageBits.prepared_list
#print axioms Polylog.Exact.PageBits.emit_eq
#print axioms Polylog.Exact.RouteBits.sub_eq
#print axioms Polylog.Exact.RouteBits.power_eq
#print axioms Polylog.Exact.RouteBits.transition_eq
#print axioms Polylog.Exact.RouteBits.start_eq
#print axioms Polylog.Exact.RouteBits.fold_eq
#print axioms Polylog.Exact.RouteBits.legal_drop
#print axioms Polylog.Exact.RouteBits.code_size
#print axioms Polylog.Exact.RouteBits.prefix_size
#print axioms Polylog.Exact.RouteBits.restore_eq
#print axioms Polylog.Exact.RouteBits.setup_eq
#print axioms Polylog.Exact.RouteBits.fromGraph_eq
#print axioms Polylog.Exact.RouteBits.state_eq
#print axioms Polylog.Exact.RouteBits.tickets_eq
#print axioms Polylog.Exact.ActiveBits.atMost_eq
#print axioms Polylog.Exact.ActiveBits.amount_eq
#print axioms Polylog.Exact.ActiveBits.levels_eq
#print axioms Polylog.Exact.ActiveBits.schedule_eq
#print axioms Polylog.Exact.ActiveBits.quota_pair
#print axioms Polylog.Exact.VisitBits.width_eq
#print axioms Polylog.Exact.VisitBits.query_eq
#print axioms Polylog.Exact.VisitBits.level_eq
#print axioms Polylog.Exact.VisitBits.page_eq
#print axioms Polylog.Exact.VisitBits.select_eq
#print axioms Polylog.Exact.VisitBits.uniform_tape

section
open Polylog.Exact.EmitBits Polylog.Fund
#guard decide (Page.level (Ticket.old (V := Fin 1) 3) = 3)
#guard decide (Page.level (Ticket.window 3 (0 : Fin 1) 7 0) = 3)
end
section
open Polylog.Work Polylog.Exact.RouteBits
open OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold

#guard start (config (chooseScale 3 2)) == code (Frame.first (chooseScale 3 2))
#guard start (config (chooseScale 1 1)) == code (Frame.first (chooseScale 1 1))
#guard sub (Nat.bits 1) (Nat.bits 2) == Nat.bits 0
#guard sub (Nat.bits 7) (Nat.bits 2) == Nat.bits 5
#guard accum (code (Frame.first (chooseScale 2 2))) == Nat.bits 1
end
section
open Polylog.Exact.ActiveBits
#guard atMost (Nat.bits 3) (Nat.bits 3)
#guard !atMost (Nat.bits 4) (Nat.bits 3)
#guard Polylog.Radius.cap 5 1 2 2 == 2
#guard Polylog.Radius.cap 5 1 2 3 == 0
#guard Polylog.Radius.cap 4 1 2 2 == 1
end
section
open Polylog.Exact.VisitBits Polylog.Fund
open Polylog.Exact.EmitBits (code)

#guard level (code (Ticket.old (V := Fin 1) 0)) == []
#guard level (code (Ticket.old (V := Fin 1) 7)) == Nat.bits 7
#guard level (code (Ticket.window 0 (0 : Fin 1) 7 11)) == []
#guard level (code (Ticket.window 9 (0 : Fin 1) 0 0)) == Nat.bits 9
end

#print axioms Polylog.Exact.TinyBits.violation_eq
#print axioms Polylog.Exact.TinyBits.test_eq
#print axioms Polylog.Exact.TinyBits.inspect_eq
#print axioms Polylog.Exact.TinyBits.inspect_old
#print axioms Polylog.Exact.TinyBits.inspect_window
#print axioms Polylog.Exact.TinyBits.radius_old
#print axioms Polylog.Exact.TinyBits.radius_window
#print axioms Polylog.Exact.TinyBits.issued
#print axioms Polylog.Exact.TinyBits.uniform_small
#print axioms Polylog.Exact.FirstBits.fetch_first
#print axioms Polylog.Exact.FirstBits.prepare_first
#print axioms Polylog.Exact.FirstBits.missing_eq
#print axioms Polylog.Exact.FirstBits.uniform_failure
#print axioms Polylog.Exact.DigitBits.difference
#print axioms Polylog.Exact.DigitBits.lastObs_eq
#print axioms Polylog.Exact.DigitBits.jointIndex_eq
#print axioms Polylog.Exact.DigitBits.outerIndex_eq
#print axioms Polylog.Exact.DigitBits.rank_eq
#print axioms Polylog.Exact.DigitBits.slot_eq
#print axioms Polylog.Exact.DigitBits.number_eq
#print axioms Polylog.Exact.DigitBits.branch_eq
#print axioms Polylog.Exact.DigitBits.digit_old
#print axioms Polylog.Exact.DigitBits.digit_window
#print axioms Polylog.Exact.NextBits.replace_eq
#print axioms Polylog.Exact.NextBits.rebuild_eq
#print axioms Polylog.Exact.NextBits.uniform_child

section
open Polylog.Fund

#guard decide (Request.mk 0 0 (∅ : Finset (Fin 1)) (fun _ _ => 1) 0).small
#guard !decide (Request.mk 1 0 ({0} : Finset (Fin 1)) (fun _ _ => 1) 1).small
#guard decide (Request.mk 1 0 ({0} : Finset (Fin 1)) (fun _ _ => 0) 1).small
#guard !decide (Request.mk 2 0 (Finset.univ : Finset (Fin 2))
    (fun i j => if i < j then 1 else 0) 1).small
#guard decide (Request.mk 1 0 ({0} : Finset (Fin 2))
    (fun i j => if i < j then 1 else 0) 1).small
end
section
open Polylog.Exact.MarkBits

#guard timeWord none == []
#guard timeWord (some 0) == [true]
#guard timeWord (some 1) == [true,true]
#guard timeWord ([4,2,1].find? (fun n => decide (n < 4))) == timeWord (some 2)
end
section
open Polylog.Exact.DigitBits Polylog.Exact.EmitBits Polylog.Fund

#guard number (Nat.bits 7) [] [] == Nat.bits 1
#guard number (Nat.bits 7) (Nat.bits 2) (Nat.bits 6) == Nat.bits 21
#guard number (Nat.bits 7) (Nat.bits 3) [] == Nat.bits 22
#guard slot (code (Ticket.window 4 (0 : Fin 1) 3 6)) == Nat.bits 6
#guard slot (code (Ticket.window 4 (0 : Fin 1) 3 0)) == []
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold

local notation "seedW" => pack (pack [false] [true] []) [] [true,false]
local notation "childW" => Polylog.Exact.NextBits.replace seedW [false,true] [true] []
#guard items (items childW) == [false]
#guard context (items childW) == [true]
#guard WordList.head (accum (items childW)) == [false,true]
#guard context childW == pairBits ([true],[])
#guard accum childW == [true,false]
end

#print axioms Polylog.Exact.StackBits.pop_cons
#print axioms Polylog.Exact.StackBits.pop_empty
#print axioms Polylog.Exact.StackBits.pop_eq
#print axioms Polylog.Exact.StackBits.iterate_eq
#print axioms Polylog.Exact.StackBits.finished
#print axioms Polylog.Exact.StackBits.run_eq
#print axioms Polylog.Exact.TaskBits.pick_eq
#print axioms Polylog.Exact.TaskBits.token_eq
#print axioms Polylog.Exact.TaskBits.job_eq
#print axioms Polylog.Exact.TaskBits.fault_eq
#print axioms Polylog.Exact.TaskBits.offer_eq
#print axioms Polylog.Exact.TaskBits.issue_eq
#print axioms Polylog.Exact.TaskBits.uniform_children
#print axioms Polylog.Exact.HandleBits.handle_pair
#print axioms Polylog.Exact.HandleBits.live_eq
#print axioms Polylog.Exact.HandleBits.uniform_handler
#print axioms Polylog.Exact.ExtentBits.radius_size
#print axioms Polylog.Exact.ExtentBits.desc_size
#print axioms Polylog.Exact.ExtentBits.job_size
#print axioms Polylog.Exact.ExtentBits.list_size
#print axioms Polylog.Exact.ExtentBits.pending_size
#print axioms Polylog.Exact.Induced.feasible
#print axioms Polylog.Exact.Induced.load
#print axioms Polylog.Exact.Induced.peak
#print axioms Polylog.Exact.Induced.retract
#print axioms Polylog.Exact.Induced.extend_feasible
#print axioms Polylog.Exact.Induced.extend_worst
#print axioms Polylog.Exact.Induced.extend_optimum
#print axioms Polylog.Exact.Induced.card
#print axioms Polylog.Exact.Induced.order
#print axioms Polylog.Exact.Induced.labels
#print axioms Polylog.Exact.Induced.name_val
#print axioms Polylog.Exact.Induced.same_site
#print axioms Polylog.Exact.Induced.same_input
#print axioms Polylog.Exact.Induced.arbitrary_vertices

section
open OAI.MetricKMedianRecovery.BitMachine Polylog.Exact.StackBits
#guard pop (fun _ => [false]) [true] == [true]
#guard pop (fun _ => [true]) [false] == [false]
#guard pop (fun _ => [true]) (true :: WordList.cons [] []) == [true]
#guard pop (fun _ => [false]) (true :: WordList.cons [] []) == [false]
#guard pop (fun _ => [true]) (true :: WordList.cons [] (WordList.cons [] [])) ==
  true :: WordList.cons [] []
#guard pop (fun _ => [false,true]) (true :: WordList.cons [] (WordList.cons [] [])) ==
  [false,true]
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact.TaskBits

#guard offer (fun _ => false) id (pairBits (pairBits (Nat.bits 1,[]),[])) == []
#guard offer (fun _ => true) id (pairBits (pairBits (Nat.bits 3,[]),[])) == []
#guard offer (fun _ => false) (fun _ => []) (pairBits (pairBits (Nat.bits 2,[]),[])) ==
  pairBits (Nat.bits 1,[])
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact.HandleBits
#guard handle (fun _ => [true]) id [] == [true]
#guard handle (fun _ => [true]) id (pairBits ([true],[])) == false :: pairBits ([],[true])
#guard handle (fun _ => []) (fun _ => []) (pairBits ([true],[])) == [true]
#guard handle (fun _ => []) (fun _ => WordList.cons [] []) (pairBits ([true],[])) ==
  true :: WordList.cons [] []
end
section
open Polylog.Exact.ScaleInput Polylog.Exact.SizeBits
#guard bagBound 0 37 == 0
#guard bagBound 2 0 == 4
#guard pairLimit 0 0 == 1
#guard pairLimit 3 2 == 9
end
section
open Polylog Polylog.Exact.Induced
private def focusTest : Graph Nat :=
  ⟨{4,9},fun _ _ => 1,fun _ _ => 2,fun x y => x < y,fun _ _ => by decide,fun _ _ => by decide⟩
#guard (focus focusTest).verts.card == 2
#guard extend focusTest (fun x => x.val+1) 4 == 5
#guard extend focusTest (fun x => x.val+1) 5 == 0
#guard Units.worst focusTest (fun _ => 0) == 4
#guard Units.worst (focus focusTest) (fun x => x.val) == 3
end

#print axioms Polylog.Exact.SweepBits.reserve_eq
#print axioms Polylog.Exact.SweepBits.history_size
#print axioms Polylog.Exact.SweepBits.loop_eq
#print axioms Polylog.Exact.SweepBits.stack_size
#print axioms Polylog.Exact.SweepBits.uniform_sweep
#print axioms Polylog.Exact.RootBits.firsts
#print axioms Polylog.Exact.RootBits.leftBlock_eq
#print axioms Polylog.Exact.RootBits.rightBlock_eq
#print axioms Polylog.Exact.RootBits.columns_eq
#print axioms Polylog.Exact.RootBits.point_clock
#print axioms Polylog.Exact.RootBits.row_eq
#print axioms Polylog.Exact.RootBits.trial_eq
#print axioms Polylog.Exact.SeedBits.count_eq
#print axioms Polylog.Exact.SeedBits.trial_eq_at
#print axioms Polylog.Exact.SeedBits.timestamps_eq
#print axioms Polylog.Exact.SeedBits.rows_eq
#print axioms Polylog.Exact.SeedBits.errorWord_eq
#print axioms Polylog.Exact.SeedBits.buffer_eq
#print axioms Polylog.Exact.SeedBits.decision_eq
#print axioms Polylog.Exact.SeedBits.uniform_seed
#print axioms Polylog.Exact.BeginBits.fuel_eq
#print axioms Polylog.Exact.BeginBits.descriptor_eq
#print axioms Polylog.Exact.BeginBits.initWord_eq
#print axioms Polylog.Exact.BeginBits.uniform_begin

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Polylog.Exact.StackBits
open WordList.Fold
#guard BoundedIteration.run (pop (fun _ => [false,true]))
    (pack [true,true] [true,true] (true :: WordList.cons [] [])) == [false,true]
#guard BoundedIteration.run (pop (fun _ => [true]))
    (pack [true,true] [true] (true :: WordList.cons [] [])) == [true]
#guard BoundedIteration.run (pop (fun _ => [false]))
    (pack [] [] [true]) == [true]
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard ((([1,2] ++ [3,4]).zip [true,false]).map Prod.fst) == [1,2]
#guard ((([1,2] ++ [3,4]).reverse.zip [true,false]).map Prod.fst).reverse == [3,4]
#guard WordList.Find.optionEncode (some []) != WordList.Find.optionEncode none
end
section
#guard ([3,2,1].drop (3-0)) == []
#guard ([3,2,1].drop (3-1)) == [1]
#guard ([3,2,1].drop (3-3)) == [3,2,1]
#guard List.range (([] : List Nat).length+1) == [0]
end
section
open Polylog.Exact.BeginBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard !((single true [] []).isEmpty)
#guard single true [true] [false] == single true [] []
#guard (single false [] []).head?.getD false
#guard single true [] [] != single false [] []
end

#print axioms Polylog.Exact.RoomBits.Fits.smaller
#print axioms Polylog.Exact.RoomBits.Fits.graph
#print axioms Polylog.Exact.RoomBits.Fits.vertices
#print axioms Polylog.Exact.RoomBits.Fits.constant
#print axioms Polylog.Exact.RoomBits.Fits.add
#print axioms Polylog.Exact.RoomBits.Fits.mul
#print axioms Polylog.Exact.RoomBits.Fits.pow
#print axioms Polylog.Exact.RoomBits.Fits.level
#print axioms Polylog.Exact.RoomBits.Fits.initial
#print axioms Polylog.Exact.RoomBits.Fits.precision
#print axioms Polylog.Exact.RoomBits.Fits.exponent
#print axioms Polylog.Exact.RoomBits.Fits.retries
#print axioms Polylog.Exact.RoomBits.Fits.records
#print axioms Polylog.Exact.RoomBits.Fits.mesh
#print axioms Polylog.Exact.RoomBits.Fits.sweep
#print axioms Polylog.Exact.RoomBits.Fits.answer
#print axioms Polylog.Exact.RoomBits.Fits.outputs
#print axioms Polylog.Exact.RoomBits.Fits.tape
#print axioms Polylog.Exact.RoomBits.Fits.route
#print axioms Polylog.Exact.RoomBits.Fits.journal
#print axioms Polylog.Exact.RoomBits.Fits.descriptor
#print axioms Polylog.Exact.RoomBits.Fits.stack
#print axioms Polylog.Exact.RoomBits.polynomial
#print axioms Polylog.Exact.PassBits.rejected
#print axioms Polylog.Exact.PassBits.started
#print axioms Polylog.Exact.PassBits.uniform_pass
#print axioms Polylog.Exact.OwnerBits.skip_eq
#print axioms Polylog.Exact.OwnerBits.skip_length
#print axioms Polylog.Exact.OwnerBits.trim_eq
#print axioms Polylog.Exact.OwnerBits.key_eq
#print axioms Polylog.Exact.OwnerBits.remaining
#print axioms Polylog.Exact.OwnerBits.supplier_eq
#print axioms Polylog.Exact.PatchBits.lastInput_eq
#print axioms Polylog.Exact.PatchBits.replace_eq
#print axioms Polylog.Exact.PatchBits.material_eq
#print axioms Polylog.Exact.PatchBits.supplier_eq
#print axioms Polylog.Exact.PatchBits.save_eq

section
open Polylog.Exact.RoomBits Polylog.Work
#guard (Frame.first (chooseScale 1 1)).k == 1
#guard (chooseScale 1 1).L == 1
#guard (chooseScale 1 1).H == 2
#guard (chooseScale 1 1).P == 800
end
section
open Polylog.Exact.PassBits
#guard drive (fun _ => []) (fun _ => [true]) id [false] == []
#guard drive (fun _ => [true]) (fun _ => [true]) id [] == [true]
#guard drive (fun _ => [true]) (fun _ => [false,true]) id [] == [false,true]
end
section
open Polylog.Work Polylog.Exact.OwnerBits Polylog.Exact.EventBits
#guard trim (route []) == []
#guard trim (route [Digit.old 3 2 1,Digit.old 0 0 0]) == []
#guard trim (route [Digit.old 3 2 1,Digit.window 0 0 0 8 2 7,Digit.old 0 0 0]) ==
  route [Digit.window 0 0 0 8 2 7,Digit.old 0 0 0]
#guard key (Nat.bits 8) (route [Digit.window 0 0 0 8 0 0]) == owner (some ([],0,0,0))
#guard key (Nat.bits 8) (route [Digit.window 2 3 4 8 2 7,Digit.old 1 1 1]) ==
  owner (some ([Digit.old 1 1 1],2,3,2))
#guard key (Nat.bits 0) (route [Digit.window 1 1 1 8 2 7]) == owner (some ([],1,1,0))
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact.EventBits
#guard WordList.tail (WordList.cons [true] []) == []
#guard WordList.tail (WordList.cons [] (WordList.cons [false] [])) == WordList.cons [false] []
#guard owner none != owner (some ([],0,0,0))
end

#print axioms Polylog.Exact.RetryBits.advance_live
#print axioms Polylog.Exact.RetryBits.advance_done
#print axioms Polylog.Exact.RetryBits.reason
#print axioms Polylog.Exact.RetryBits.repair
#print axioms Polylog.Exact.RetryBits.uniform_advance
#print axioms Polylog.Exact.HaltBits.witness
#print axioms Polylog.Exact.HaltBits.sizes
#print axioms Polylog.Exact.HaltBits.execute_eq
#print axioms Polylog.Exact.HaltBits.source_size
#print axioms Polylog.Exact.HaltBits.keep
#print axioms Polylog.Exact.HaltBits.uniform_trial
#print axioms Polylog.Exact.VerdictBits.root_eq
#print axioms Polylog.Exact.VerdictBits.present
#print axioms Polylog.Exact.VerdictBits.uniform_test
#print axioms Polylog.Exact.BisectBits.clock
#print axioms Polylog.Exact.BisectBits.inside
#print axioms Polylog.Exact.BisectBits.selected_le
#print axioms Polylog.Exact.BisectBits.recover
#print axioms Polylog.Exact.BisectBits.verdict
#print axioms Polylog.Exact.BisectBits.step_eq
#print axioms Polylog.Exact.BisectBits.steps
#print axioms Polylog.Exact.BisectBits.room
#print axioms Polylog.Exact.BisectBits.search_eq
#print axioms Polylog.Exact.BisectBits.uniform_budget

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact.Compile
#guard (discardPrefix (pairBits ([true],true :: Nat.bits 0))).tail == Nat.bits 0
#guard (discardPrefix (pairBits ([],true :: Nat.bits 9))).tail == Nat.bits 9
#guard (false :: ([] : List Bool)) != []
end
section
open Polylog.Work
#guard drive (fun n : Nat => (Sum.inl n : Nat ⊕ Nat)) 0 3 == none
#guard drive (fun n : Nat => (Sum.inl n : Nat ⊕ Nat)) 1 3 == some 3
#guard drive (fun n : Nat => if n = 0 then Sum.inl n else Sum.inr (n-1)) 3 2 == some 0
#guard drive (fun n : Nat => if n = 0 then Sum.inl n else Sum.inr (n-1)) 2 2 == none
end
section
#guard ((none : Option Nat).map (fun _ => 0)).isSome == false
#guard ((some 0).map (fun _ => 0)).isSome
end
section
open Polylog.Exact.BisectBits
#guard select (fun _ => false) 0 == none
#guard select (fun _ => true) 0 == some 0
#guard select (fun _ => true) 15 == some 0
#guard select (fun k => decide (k = 8)) 8 == some 8
#guard select (fun k => decide (k = 4 ∨ k = 6 ∨ k = 8)) 8 == some 4
#guard select (fun k => decide (k = 3)) 8 == none
end

#print axioms Polylog.Fund.Tally.batch_bound
#print axioms Polylog.Fund.Tally.child_entry
#print axioms Polylog.Fund.Tally.scheduled_fee
#print axioms Polylog.Fund.Tally.deposit_fee
#print axioms Polylog.Fund.Tally.turn_bound
#print axioms Polylog.Fund.Tally.pick_bound
#print axioms Polylog.Fund.Tally.rounds_bound
#print axioms Polylog.Fund.Tally.node_bound
#print axioms Polylog.Fund.Tally.leaf
#print axioms Polylog.Fund.Tally.merge
#print axioms Polylog.Fund.Tally.fallback
#print axioms Polylog.Fund.Tally.walk
#print axioms Polylog.Fund.Tally.final_counters
#print axioms Polylog.Fund.Tally.pointwise
#print axioms Polylog.Fund.Tally.total
#print axioms Polylog.Fund.Tally.empty
#print axioms Polylog.Fund.Tally.successful
#print axioms Polylog.Fund.Tally.graph_bound
#print axioms Polylog.Fund.Tally.Below.refl
#print axioms Polylog.Fund.Tally.Below.trans
#print axioms Polylog.Fund.Tally.grows_collect
#print axioms Polylog.Fund.Tally.collect_split
#print axioms Polylog.Fund.Tally.collect_cap
#print axioms Polylog.Fund.Tally.grows_turn
#print axioms Polylog.Fund.Tally.grows_pick
#print axioms Polylog.Fund.Tally.grows_loop
#print axioms Polylog.Fund.Tally.loop_label
#print axioms Polylog.Fund.Tally.run_label
#print axioms Polylog.Fund.Tally.grows_node
#print axioms Polylog.Fund.Tally.grows_run

section
open Polylog Polylog.Fund Polylog.Fund.Tally
#guard Tally.batch (fun (_ : Nat) (s : Ledger Nat) => (fun _ => 0,s))
    (fun i _ _ => i) [2,3,2] Ledger.start 0 == 7
#guard rounds (fun _ s => (fun _ => true,s)) (fun _ _ _ => 3)
    9 ({0,1} : Finset Nat) Ledger.start 0 == 3
#guard rounds (fun _ s => (fun _ => false,s)) (fun _ _ _ => 3)
    9 ({0,1} : Finset Nat) Ledger.start 0 == 27
#guard rounds (fun _ s => (fun _ => false,s)) (fun _ _ _ => 3)
    9 (∅ : Finset Nat) Ledger.start 0 == 0
end
section
open Polylog Polylog.Fund
#guard reserve ({0,1} : Finset Nat) (2^3) 1 == 8
#guard reserve ({0,1} : Finset Nat) (2^3) 2 == 0
#guard requests (oldCost 3 (fun _ => ({0} : Finset Nat))) [0,1,2] 0 == 7
#guard requests (oldCost 3 (fun _ => ({0} : Finset Nat))) [0,1,2] 1 == 0
end
section
open Polylog
#guard (Ledger.start : Ledger Nat).entries 0 == 0
#guard (Ledger.start : Ledger Nat).payments 1 == 0
#guard (0 : Nat) * (8*0 * (2*0+1)) == 0
#guard (1 : Nat) * (8*1 * (2*1+1)) == 24
end
section
open Polylog
private def growExample : Rounds.Step Nat (Ledger Nat) :=
  fun _ s => (fun v => v == 0,s)
#guard (Rounds.run growExample 2 {0,1} Ledger.start).1 0 == 0
#guard (Rounds.run growExample 2 {0,1} Ledger.start).1 1 == 2
#guard (Rounds.run growExample 2 {0,1} Ledger.start).1 3 == 2
#guard (Rounds.run growExample 2 ∅ Ledger.start).1 3 == 0
end

#print axioms Polylog.Fund.Tally.mass_batch
#print axioms Polylog.Fund.Tally.mass_loop
#print axioms Polylog.Fund.Tally.mass_unit
#print axioms Polylog.Fund.Tally.mass_node
#print axioms Polylog.Fund.Tally.card_le_mass
#print axioms Polylog.Fund.Tally.mass_pos
#print axioms Polylog.Fund.Dialogue.Paid.chain_rule
#print axioms Polylog.Fund.Dialogue.Covers.relax
#print axioms Polylog.Fund.Dialogue.returned
#print axioms Polylog.Fund.Dialogue.Covers.then_do
#print axioms Polylog.Fund.Dialogue.Covers.map
#print axioms Polylog.Fund.Dialogue.requested
#print axioms Polylog.Fund.Dialogue.Ready.advance
#print axioms Polylog.Fund.Dialogue.Ready.iterate
#print axioms Polylog.Fund.Dialogue.Ready.stopped
#print axioms Polylog.Fund.Dialogue.initial
#print axioms Polylog.Fund.Dialogue.clock
#print axioms Polylog.Fund.Dialogue.History.replies
#print axioms Polylog.Fund.Dialogue.pending_fit
#print axioms Polylog.Fund.Dialogue.Ready.fits
#print axioms Polylog.Fund.Dialogue.cells_tick
#print axioms Polylog.Fund.Dialogue.cells_run

section
open Polylog Polylog.Fund Polylog.Fund.Tally
#guard mass ({0,1,2} : Finset Nat) (fun _ => reserve {1,2} 1) Ledger.start == 2
#guard mass ({0,1,2} : Finset Nat) (fun _ => reserve ∅ 1) Ledger.start == 0
#guard mass ({0,1} : Finset Nat) (batch (fun (_ : Nat) (s : Ledger Nat) => (fun _ => 0,s))
    (fun i _ v => i+v) [1,2,1]) Ledger.start == 11
end
section
open Polylog.Fund.Dialogue
private def dialogueTest : Read Nat Nat Nat := chain (ask 1) (fun x => convert (x+·) (ask 2))
#guard match dialogueTest [] with | .error j => j == 1 | _ => false
#guard match dialogueTest [3] with | .error j => j == 2 | _ => false
#guard match dialogueTest [3,5,7] with | .ok p => p == (8,[7]) | _ => false
end
section
open Polylog.Fund.Dialogue
private def replyTest : Nat → Read Nat Nat Nat
  | 0 => ret 7
  | _+1 => chain (ask 0) (fun x => convert (x+·) (ask 0))
#guard match (tick replyTest)^[1] (start 1) with
  | .inr l => l == [(0,[]),(1,[])] | _ => false
#guard match (tick replyTest)^[4] (start 1) with
  | .inr l => l == [(1,[7,7])] | _ => false
#guard match (tick replyTest)^[5] (start 1) with
  | .inl a => a == 14 | _ => false
#guard match (tick replyTest)^[9] (start 1) with
  | .inl a => a == 14 | _ => false
end
section
open Polylog.Fund.Dialogue
#guard cells (start 0 : State Nat Nat) == 1
#guard cells (.inr [(0,[1,2]),(0,[])] : State Nat Nat) == 4
#guard cells (deliver 9 [(3,[1]),(4,[])] : State Nat Nat) == 4
#guard cells (deliver 9 [] : State Nat Nat) == 0
end

#print axioms Polylog.Fund.Replay.rows_ok
#print axioms Polylog.Fund.Replay.gather_ok
#print axioms Polylog.Fund.Replay.fresh_stamp
#print axioms Polylog.Fund.Replay.colored_stamp
#print axioms Polylog.Fund.Replay.mark_eq
#print axioms Polylog.Fund.Replay.mark_rows
#print axioms Polylog.Fund.Replay.stamped_le
#print axioms Polylog.Fund.Replay.paint_ok
#print axioms Polylog.Fund.Replay.run_ok
#print axioms Polylog.Fund.Replay.turn_ok
#print axioms Polylog.Fund.Replay.choose_ok
#print axioms Polylog.Fund.Replay.body_ok
#print axioms Polylog.Fund.Replay.merge_ok

section
open Polylog Polylog.Fund.Replay
private def testReplyReaderRows (i : Nat) : Query Nat Nat := fun _ => Polylog.Fund.Dialogue.ask i
private def testReply (i : Nat) : Answer Nat := (fun _ => i,Ledger.start)
#guard match gather testReplyReaderRows [3,3] Ledger.start [testReply 4,testReply 9] with
  | .ok (z,_) => z.1 3 0 == 4 | _ => false
#guard match gather testReplyReaderRows [3,3] Ledger.start [testReply 4] with
  | .error i => i == 3 | _ => false
#guard match gather testReplyReaderRows [] Ledger.start [testReply 4] with
  | .ok (z,l) => z.1 3 0 == 0 && l.length == 1 | _ => false
end
section
open Polylog Polylog.Fund.Replay
#guard mark 0 0 true == 0
#guard mark 0 0 false == 1
#guard mark 4 2 false == 2
#guard mark 4 4 true == 4
private def testDye : Move Nat Nat := fun _ s => Polylog.Fund.Dialogue.ret (fun v => v == 0,s)
#guard match run testDye {0,1} Ledger.start [] with | .ok (a,_) => a.1 0 == 0 | _ => false
#guard match run testDye {0,1} Ledger.start [] with | .ok (a,_) => a.1 1 == 2 | _ => false
#guard match run testDye ∅ Ledger.start [] with | .ok (a,_) => a.1 1 == 0 | _ => false
end
section
open Polylog.Fund
#guard decide ((Ticket.window 1 4 2 0 : Ticket Nat) ≠ .window 1 4 2 1)
#guard decide ((Ticket.window 1 4 2 0 : Ticket Nat) ≠ .window 1 4 1 0)
#guard decide ((Ticket.window 0 0 0 0 : Ticket Nat) ≠ .old 0)
end
section
open Polylog Polylog.Fund
#guard ([4,2,7] : List Nat).idxOf 2 == 1
#guard ([4,2,7] : List Nat).idxOf 3 == 3
#guard (1+0+0-1 : Nat) == 0
end

#print axioms Polylog.Fund.Replay.unique_reply
#print axioms Polylog.Fund.Replay.initial_below
#print axioms Polylog.Fund.Replay.labels_le
#print axioms Polylog.Fund.Replay.send_ok
#print axioms Polylog.Fund.Replay.accounted
#print axioms Polylog.Fund.Replay.root_proper
#print axioms Polylog.Fund.Replay.root_covers
#print axioms Polylog.Fund.Replay.finish
#print axioms Polylog.Fund.Replay.bounded
#print axioms Polylog.Fund.Replay.recover_eq
#print axioms Polylog.Fund.Replay.fromLog_some
#print axioms Polylog.Fund.Replay.terminal
#print axioms Polylog.Fund.Replay.bindChosen
#print axioms Polylog.Fund.Replay.solver
#print axioms Polylog.Exact.ReplyBits.advance_cons
#print axioms Polylog.Exact.ReplyBits.frame_snoc
#print axioms Polylog.Exact.ReplyBits.deliver_eq
#print axioms Polylog.Exact.ReplyBits.advance_eq
#print axioms Polylog.Exact.ReplyBits.advance_many
#print axioms Polylog.Exact.ReplyBits.final_eq
#print axioms Polylog.Exact.ReplyBits.stack_size
#print axioms Polylog.Exact.ReplyBits.state_size
#print axioms Polylog.Exact.ReplyBits.allocation_eq
#print axioms Polylog.Exact.ReplyBits.prefix_size
#print axioms Polylog.Exact.ReplyBits.execute_eq

section
open Polylog Polylog.Fund.Replay
#guard (zeroReply (Ledger.start : Ledger Nat)).1 0 == 0
#guard (zeroReply (Ledger.start : Ledger Nat)).2.payments 7 == 0
private def resumeTest : Ledger Nat := ⟨fun v => v + 3, fun v => v + 8⟩
#guard (zeroReply resumeTest).2.entries 11 == 14
#guard (zeroReply resumeTest).2.payments 11 == 19
end
section
open Polylog.Fund.Replay
#guard ticks 0 == 1
#guard ticks 1 == 49
#guard ticks 2 == 321
#guard ticks 3 == 1009
end
section
open Polylog.Exact.ReplyBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard deliverWord [] [] == [false]
#guard deliverWord [false,true] [] == [false,false,true]
#guard advance (fun _ => [true]) [false,true] == [false,true]
#guard advance (fun _ => [false,true]) (true :: WordList.cons [] []) == [false,true]
#guard advance (fun _ => [true]) (true :: WordList.cons [] []) ==
  true :: WordList.cons (pairBits ([],[])) (WordList.cons [] [])
#guard deliverWord [] (WordList.cons (pairBits ([],[])) []) ==
  true :: WordList.cons (pairBits ([],WordList.cons [] [])) []
end
section
open Polylog.Exact.ReplyBits
#guard (initialWord []).length == 5
#guard (initialWord [true]).length == 9
#guard (initialWord [true,false]).length == 13
#guard (1+2)*(4*2+4)+1 == 37
end

#print axioms Polylog.Exact.LabelBits.as_set
#print axioms Polylog.Exact.LabelBits.vector_length
#print axioms Polylog.Exact.LabelBits.zeroes_eq
#print axioms Polylog.Exact.LabelBits.empty_eq
#print axioms Polylog.Exact.LabelBits.starting_eq
#print axioms Polylog.Exact.LabelBits.start_eq
#print axioms Polylog.Exact.LabelBits.project
#print axioms Polylog.Exact.LabelBits.book_size
#print axioms Polylog.Exact.LabelBits.width
#print axioms Polylog.Exact.LabelBits.fits
#print axioms Polylog.Exact.LabelBits.polynomial
#print axioms Polylog.Exact.LabelBits.time_le
#print axioms Polylog.Exact.LabelBits.readout_ok
#print axioms Polylog.Exact.LabelBits.readout_eq
#print axioms Polylog.Exact.LabelBits.uniform_trial
#print axioms Polylog.Exact.LabelBits.uniform_full
#print axioms Polylog.Exact.LabelBits.uniform_vertices

section
open Polylog.Exact.LabelBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard zeroes [] == []
#guard zeroes (WordList.cons [false,true] []) == WordList.cons [] []
#guard zeroes (WordList.cons [] (WordList.cons [false] [])) ==
  WordList.cons [] (WordList.cons [] [])
#guard starting [] == [false]
#guard emptyOutput [false] == [false,false]
end
section
open Polylog.Exact.LabelBits
#guard bookLimit 0 == 1
#guard bookLimit 1 == 63
#guard envelope 0 0 0 == 8
#guard envelope 1 0 0 == 196
#guard envelope 1 1 5 == 210
end
section
open Polylog.Exact.LabelBits
example (f : List Bool → List Bool) (c w : List Bool) : readout f c w [] = [] := rfl
example (f : List Bool → List Bool) (c w xs : List Bool) :
    readout f c w (false :: xs) = [] := rfl
#guard (2 * (1 - 1 : Nat) + 1) == 1
#guard (2 * (24 - 1 : Nat) + 1) ≤ Polylog.Fund.Replay.ticks 1
end
section
open Polylog.Exact.LabelBits
#guard finish (fun _ => []) (fun _ => []) [] == [true]
#guard finish (fun _ => []) (fun _ => [true]) [true] == []
#guard finish (fun _ => [true]) (fun _ => [true,false]) [true] == [true,false]
#guard finish (fun _ => [true,true]) (fun _ => [true,true]) [false] == [true,true]
end

#print axioms Polylog.Exact.ReadBits.from_history
#print axioms Polylog.Exact.ReadBits.Valid.first
#print axioms Polylog.Exact.ReadBits.Valid.rest
#print axioms Polylog.Exact.ReadBits.request_cons
#print axioms Polylog.Exact.ReadBits.pure_run
#print axioms Polylog.Exact.ReadBits.Runs.bind
#print axioms Polylog.Exact.ReadBits.Runs.congr
#print axioms Polylog.Exact.ReadBits.ask_run
#print axioms Polylog.Exact.ReadBits.Runs.map
#print axioms Polylog.Exact.ReadBits.Runs.reply
#print axioms Polylog.Exact.LabelBits.shell_stop
#print axioms Polylog.Exact.LabelBits.shell_live
#print axioms Polylog.Exact.LabelBits.page_ready
#print axioms Polylog.Exact.LabelBits.paid_children
#print axioms Polylog.Exact.LabelBits.Core.handler
#print axioms Polylog.Exact.LabelBits.Core.uniform
#print axioms Polylog.Fund.Replay.Matched.last_cons
#print axioms Polylog.Fund.Replay.Matched.inactive
#print axioms Polylog.Fund.Replay.Matched.skip
#print axioms Polylog.Fund.Replay.Matched.next_reply
#print axioms Polylog.Fund.Replay.Matched.missing
#print axioms Polylog.Fund.Replay.Matched.Simple.rows_eq
#print axioms Polylog.Fund.Replay.Matched.Simple.gather_eq
#print axioms Polylog.Fund.Replay.Matched.simple_send
#print axioms Polylog.Exact.ReadBits.fixed_prefix
#print axioms Polylog.Exact.ReadBits.replay_single
#print axioms Polylog.Exact.ReadBits.matched
#print axioms Polylog.Exact.ReadBits.gathered

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard request [] [] == [true]
#guard request [false] [] == [true,false]
#guard request [true] (WordList.cons [] []) == [false,false]
#guard request [] (WordList.cons [false] [true]) == valueWord [false] [true]
#guard respond (valueWord [true] [false]) == [false,true]
#guard respond [true,false] == [true,false]
#guard continueWith (fun _ => []) [true,false] == [true,false]
#guard continueWith id (valueWord [] [true]) == [false,true]
#guard replaceValue List.reverse (valueWord [true,false] [true]) == valueWord [false,true] [true]
end
section
open Polylog.Exact.LabelBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard shell id (packet [] [] [false] []) == [false,false,false]
#guard shell id (packet [] [true] [false] [true]) == [false,false,false]
#guard shell (fun _ => [true,false]) (packet [false] [] [] []) == [true,false]
#guard shell (fun _ => [false,false]) (packet [false] [] [] []) == [false]
end
section
open Polylog Polylog.Fund Polylog.Fund.Replay Polylog.Fund.Replay.Matched
private def sampleReply (n : ℕ) : Answer Unit :=
  (fun _ => n,⟨fun _ => n+1,fun _ => n+2⟩)
private def sampleRead (l : List ℕ) (h : List ℕ) : ℕ × ℕ × ℕ :=
  match report (fun i s => (i,s.entries ())) l Ledger.start [] (h.map sampleReply) with
  | .error (i,c) => (0,i,c)
  | .ok ((f,s),u) => (u.length+1,f 1 (),s.entries ())
#guard sampleRead [] [] == (1,0,0)
#guard sampleRead [1] [] == (0,1,0)
#guard sampleRead [1,2] [4] == (0,2,5)
#guard sampleRead [1,1] [4,8] == (1,4,9)
#guard sampleRead [1,1] [4,8,7] == (2,4,9)
#guard sampleRead [3] [2,10,20] == (3,0,3)
#guard sampleRead [] [2] == (2,0,0)
end
section
open Polylog Polylog.Fund.Replay Polylog.Exact.ReadBits
private def exampleAnswers : List (Answer Unit) :=
  [(fun _ => 8,Ledger.start),(fun _ => 2,Ledger.start)]
#guard (tableValue [3,3] Ledger.start exampleAnswers).1 3 () == 8
#guard (tableValue [0,3] Ledger.start exampleAnswers).1 3 () == 2
#guard (tableValue [1,2] Ledger.start exampleAnswers).1 3 () == 0
end

#print axioms Polylog.Exact.ReadBits.drop_fold
#print axioms Polylog.Exact.ReadBits.trim_encode
#print axioms Polylog.Exact.ReadBits.trim_eq
#print axioms Polylog.Exact.ReadBits.match_eq
#print axioms Polylog.Exact.ReadBits.zip_front
#print axioms Polylog.Exact.ReadBits.head_list
#print axioms Polylog.Exact.ReadBits.live_list
#print axioms Polylog.Exact.ReadBits.final_eq
#print axioms Polylog.Exact.ReadBits.relay_eq
#print axioms Polylog.Exact.ReadBits.relay_run
#print axioms Polylog.Exact.ReadBits.payload_pair
#print axioms Polylog.Exact.ReadBits.rows_eq
#print axioms Polylog.Exact.ReadBits.read_eq
#print axioms Polylog.Exact.ReadBits.ledger_eq
#print axioms Polylog.Exact.ReadBits.set_empty
#print axioms Polylog.Exact.ReadBits.eligible_eq
#print axioms Polylog.Exact.ReadBits.selected
#print axioms Polylog.Exact.ReadBits.forward_eq

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard dropOne (pack [] [true] []) == []
#guard dropOne (pack [] [false] (WordList.cons [false] [true])) == [true]
#guard finalBook [false,true] [] == [false,true]
#guard finalBook [] (WordList.cons (pairBits ([],pairBits ([],[true]))) []) == [true]
#guard finalBook [] (WordList.cons (pairBits ([],pairBits ([],[false])))
  (WordList.cons (pairBits ([true],pairBits ([false],[true]))) [])) == [true]
#guard ([1,2].zip ([4,5,6].take 2)) == [(1,4),(2,5)]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard deliverRows id [] [] [false] [] [] == valueWord (pairBits ([],[false])) []
#guard deliverRows id [] (WordList.cons [] []) [false] [] [] == true :: pack [] [] [false]
#guard deliverRows id [true] (WordList.cons [true] []) [false] [] [] ==
  true :: pack [true] [true] [false]
#guard deliverRows id [] [] [] [] [true] == valueWord (pairBits ([],[])) [true]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard payloadOr [true] [] == [true]
#guard payloadOr [true] (pairBits ([],pairBits ([],[]))) == []
#guard payloadOr [true] (pairBits ([false],pairBits ([false],[true]))) == [false]
#guard payloadOr [] (pairBits ([true],pairBits ([true,false],[false]))) == [true,false]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard detail id (pack [true] [false] []) [] == pairBits ([false],[])
#guard forward id id (pack (pack [true] [false] []) [false,true] [true]) ==
  pack (pairBits ([true],[false])) [false,true] [true]
#guard forward (fun _ => []) id (pack (pack [true] [false] []) [true] []) ==
  pack [] [true] []
end

#print axioms Polylog.Exact.ReadBits.uniform_issue
#print axioms Polylog.Exact.ReadBits.forward_issued
#print axioms Polylog.Exact.ReadBits.dispatch_run
#print axioms Polylog.Exact.ReadBits.miss_eq
#print axioms Polylog.Exact.ReadBits.leftover_eq
#print axioms Polylog.Exact.ReadBits.update_eq
#print axioms Polylog.Exact.ReadBits.tint_eq
#print axioms Polylog.Exact.ReadBits.fresh_eq
#print axioms Polylog.Exact.ReadBits.output_eq
#print axioms Polylog.Exact.ReadBits.colors_live
#print axioms Polylog.Exact.ReadBits.colors_book
#print axioms Polylog.Exact.ReadBits.brush_eq
#print axioms Polylog.Exact.ReadBits.color_size
#print axioms Polylog.Exact.ReadBits.stroke_stop
#print axioms Polylog.Exact.ReadBits.stroke_empty
#print axioms Polylog.Exact.ReadBits.stroke_active
#print axioms Polylog.Exact.ReadBits.iterate_continue
#print axioms Polylog.Exact.ReadBits.after_eq
#print axioms Polylog.Exact.ReadBits.cycle_eq

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard forward id id (pack (pack [false] [] []) [] [true]) ==
  pack (pairBits ([false],[])) [] [true]
#guard forward (fun _ => []) id (pack (pack [true] [] [false]) [true] [false]) ==
  pack [] [true] [false]
end
section
open Polylog.Exact.ReadBits
open Polylog.Fund.Replay
#guard mark 0 0 false == 1
#guard mark 0 0 true == 0
#guard mark 4 2 false == 2
#guard mark 4 4 false == 5
#guard mark 4 4 true == 4
#guard increment [] == [true]
#guard increment [true,true] == [false,false,true]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard items (fresh [true,false] [false]) == [true,false]
#guard context (fresh [true,false] [false]) == []
#guard accum (fresh [] [false]) == [false,false]
#guard colorLimit 0 == 4
#guard colorLimit 1 == 84
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard items (moveInput [true] [] [false] []) == [true]
#guard context (moveInput [] [false,true] [true] []) == [false,true]
#guard accum (moveInput [] [] [false] [true]) == pairBits ([false],[true])
example (w : List Bool) : stroke id [] (true :: w) = true :: w := rfl
example (t : List Bool) : stroke id [] (valueWord (pack [] [] []) t) =
    valueWord (pack [] [] []) t := rfl
end

#print axioms Polylog.Exact.ReadBits.early_request
#print axioms Polylog.Exact.ReadBits.Valid.earlier
#print axioms Polylog.Exact.ReadBits.paint_join
#print axioms Polylog.Exact.ReadBits.paint_prefix
#print axioms Polylog.Exact.ReadBits.colorCost_eq
#print axioms Polylog.Exact.ReadBits.liveCost_eq
#print axioms Polylog.Exact.ReadBits.value_length
#print axioms Polylog.Exact.ReadBits.tape_suffix
#print axioms Polylog.Exact.ReadBits.live_length
#print axioms Polylog.Exact.ReadBits.paint_live
#print axioms Polylog.Exact.ReadBits.act_eq
#print axioms Polylog.Exact.ReadBits.act_fold
#print axioms Polylog.Exact.ReadBits.capacity_eq
#print axioms Polylog.Exact.ReadBits.storage_eq
#print axioms Polylog.Exact.ReadBits.one_more
#print axioms Polylog.Exact.ReadBits.all_steps
#print axioms Polylog.Exact.ReadBits.repeat_eq
#print axioms Polylog.Exact.ReadBits.vertex_length
#print axioms Polylog.Exact.ReadBits.Runs.restrict
#print axioms Polylog.Exact.ReadBits.apply_fold
#print axioms Polylog.Exact.ReadBits.fill_run

section
open Polylog Polylog.Fund Polylog.Fund.Replay
private def allIn : Rounds.Step Nat (Ledger Nat) := fun _ s => (fun _ => true,s)
private def noneIn : Rounds.Step Nat (Ledger Nat) := fun _ s => (fun _ => false,s)
#guard ((Bare.paint allIn)^[5] (Bare.fresh {3,4} Ledger.start)).count == 1
#guard ((Bare.paint noneIn)^[5] (Bare.fresh {3,4} Ledger.start)).count == 5
#guard ((Bare.paint allIn)^[5] (Bare.fresh ∅ Ledger.start)).count == 0
#guard (Bare.output ((Bare.paint noneIn)^[5] (Bare.fresh {3,4} Ledger.start))).1 3 == 5
#guard (Bare.output ((Bare.paint allIn)^[3] (Bare.fresh {3,4} Ledger.start))).1 9 == 0
end
section
open Polylog.Exact.ReadBits
#guard (valueWord [] []).length == 2
#guard (valueWord [true] [false,true]).length == 6
#guard 2*colorLimit 0+1+0+1 == 10
#guard 2*colorLimit 1+1+1+1 == 171
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard (pack [] [] []).length == 2
#guard (pack [false] [true] [false,true]).length == 8
#guard (pack [] [true,false] [true]).length == 7
example (f : List Bool → List Bool) (e x w : List Bool) :
    act f (pack e x w) = stroke f e w := act_eq _ _ _ _
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard replaceValue accum (valueWord (fresh [] [false]) []) == valueWord [false,false] []
#guard replaceValue accum [true,false,true] == [true,false,true]
#guard replaceValue accum (valueWord (pack [false] [] [true]) [true,false]) ==
  valueWord [true] [true,false]
end

#print axioms Polylog.Exact.ReadBits.names_eq
#print axioms Polylog.Exact.ReadBits.assemble_eq
#print axioms Polylog.Exact.ReadBits.assemble_run
#print axioms Polylog.Exact.ReadBits.rounds_grow
#print axioms Polylog.Exact.ReadBits.combined
#print axioms Polylog.Exact.ReadBits.core_of_pieces
#print axioms Polylog.Exact.ReadBits.uniform_pieces
#print axioms Polylog.Exact.ReadBits.lastSet_eq
#print axioms Polylog.Exact.ReadBits.prior_set
#print axioms Polylog.Exact.ReadBits.commonSet_eq
#print axioms Polylog.Exact.ReadBits.uniform_entries
#print axioms Polylog.Exact.ReadBits.prior_filter
#print axioms Polylog.Exact.ReadBits.liveKeys_eq
#print axioms Polylog.Exact.ReadBits.oldKeys_eq
#print axioms Polylog.Exact.ReadBits.oldSupplies
#print axioms Polylog.Exact.ReadBits.uniform_prior
#print axioms Polylog.Exact.ReadBits.uniform_with_move
#print axioms Polylog.Exact.ReadBits.firstCode_eq
#print axioms Polylog.Exact.ReadBits.everyRow_eq
#print axioms Polylog.Exact.ReadBits.left_filter
#print axioms Polylog.Exact.ReadBits.all_triples
#print axioms Polylog.Exact.ReadBits.first_live
#print axioms Polylog.Exact.ReadBits.requestOrder_eq
#print axioms Polylog.Exact.ReadBits.ballot_eq
#print axioms Polylog.Exact.ReadBits.elect_eq

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard items (discardPrefix (shared [true] [] [false])) == [true]
#guard context (discardPrefix (shared [] [true] [false])) == [true]
#guard accum (discardPrefix (shared [] [] [false,true])) == [false,true]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard items (discardPrefix (shared [true,false] [] [false])) == [true,false]
#guard extractPrefix (pairBits ([],[true])) == []
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard !hasDomain (fun _ => pairBits ([false],[])) []
#guard hasDomain (fun _ => pairBits ([false],[false])) []
#guard ([0,1,2,3].filter (fun n => decide (n < 3))).filter (fun n => decide (0 < n)) == [1,2]
end
section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Find (optionEncode)
#guard optionEncode (some []) == [true]
#guard optionEncode none == []
#guard (([1,3].product ([2,1].product [2,1])).find? (fun x => x.2.2 == 1)) == some (1,2,1)
end

#print axioms Polylog.Exact.WindowLogic.one_scan
#print axioms Polylog.Exact.WindowLogic.side_eq
#print axioms Polylog.Exact.WindowLogic.passed_eq
#print axioms Polylog.Exact.WindowLogic.member_count
#print axioms Polylog.Exact.WindowLogic.pass_count
#print axioms Polylog.Exact.WindowLogic.post_eq
#print axioms Polylog.Exact.ReadBits.needed_eq
#print axioms Polylog.Exact.ReadBits.finalData_eq
#print axioms Polylog.Exact.ReadBits.finalDomain_eq
#print axioms Polylog.Exact.ReadBits.panel_eq
#print axioms Polylog.Exact.ReadBits.readPanel_eq
#print axioms Polylog.Exact.ReadBits.panelAt_eq
#print axioms Polylog.Exact.ReadBits.listed_eq
#print axioms Polylog.Exact.ReadBits.densePoint_eq
#print axioms Polylog.Exact.ReadBits.everywhere_eq
#print axioms Polylog.Exact.ReadBits.anchorBall_eq
#print axioms Polylog.Exact.ReadBits.registered_eq
#print axioms Polylog.Exact.ReadBits.screen_eq
#print axioms Polylog.Exact.ReadBits.selectAt_eq
#print axioms Polylog.Exact.ReadBits.picked_eq
#print axioms Polylog.Exact.ReadBits.retAll_eq
#print axioms Polylog.Exact.ReadBits.move_of_turn
#print axioms Polylog.Exact.ReadBits.uniform_with_turn

section
open Polylog
open Polylog.Exact.WindowLogic
private def windowsZero : Windows Unit Unit :=
  ⟨fun _ _ => 1,fun _ _ => 1,1,0,by decide,by intro i j k _ h; exact (Nat.not_lt_zero k h).elim⟩
#guard (passed windowsZero () ((),0))
#guard (!decide (windowsZero.y () () < windowsZero.left ((),0)))
#guard (lowerHits windowsZero [((),0),((),0)] ()).length == 2
#guard windowsZero.live [] ()
end
section
open Polylog Polylog.Exact.ReadBits
#guard Quota.threshold 0 == Quota.density 0
#guard Quota.threshold 16 == Quota.density 8
#guard Quota.threshold 18 == Quota.density 9
#guard Quota.threshold 32 == Quota.density 16
end
section
open Polylog.Anchor
#guard eligible (∅ : Finset ℕ) (fun _ _ => 0) 0 0 7
#guard !eligible (∅ : Finset ℕ) (fun _ _ => 0) 0 1 7
#guard eligible ({0} : Finset ℕ) (fun _ _ => 1) 1 1 7
#guard !eligible ({0} : Finset ℕ) (fun _ _ => 1) 0 1 7
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Find (optionEncode)
#guard routePick id (optionEncode (some [])) [] == pairBits ([],[])
#guard routePick id (optionEncode (some [false,true])) [false] == pairBits ([false,true],[false])
#guard retAll (moveInput (pairBits ([true],[])) [] [false] [true]) ==
  valueWord (pairBits ([true],[false])) [true]
end

#print axioms Polylog.Exact.ScoreBits.product_bits
#print axioms Polylog.Exact.ScoreBits.product_prefix
#print axioms Polylog.Exact.ScoreBits.fold_times
#print axioms Polylog.Exact.ScoreBits.times_eq
#print axioms Polylog.Exact.ScoreBits.powerQ_eq
#print axioms Polylog.Exact.ScoreBits.scalar_walk
#print axioms Polylog.Exact.ScoreBits.productOf_eq
#print axioms Polylog.Exact.ScoreBits.sumOf_eq
#print axioms Polylog.Exact.ScoreBits.difference_eq
#print axioms Polylog.Exact.ScoreBits.best_earlier
#print axioms Polylog.Exact.ScoreBits.minimal_first
#print axioms Polylog.Exact.ScoreBits.leastRow_eq
#print axioms Polylog.Exact.ScoreBits.leastIndex_eq
#print axioms Polylog.Exact.ScoreBits.minimize_eq
#print axioms Polylog.Exact.ScoreBits.column_cons
#print axioms Polylog.Exact.ScoreBits.column_nil
#print axioms Polylog.Exact.ScoreBits.choices_cons
#print axioms Polylog.Exact.ScoreBits.chooseRank_eq
#print axioms Polylog.Exact.ScoreBits.partial_choices
#print axioms Polylog.Exact.ScoreBits.ranks_prefix
#print axioms Polylog.Exact.ScoreBits.rank_keys
#print axioms Polylog.Exact.ScoreBits.rank_bound
#print axioms Polylog.Exact.ScoreBits.ranks_fold
#print axioms Polylog.Exact.ScoreBits.rankSpace_eq
#print axioms Polylog.Exact.ScoreBits.rankState_size
#print axioms Polylog.Exact.ScoreBits.rankLoop_eq
#print axioms Polylog.Exact.ScoreBits.rankList_eq

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Polylog.Exact.ScoreBits
#guard difference (BinaryRational.encode 2) (BinaryRational.encode 3) == BinaryRational.encode (-1)
#guard difference (BinaryRational.encode (1/3)) (BinaryRational.encode (1/3)) == BinaryRational.encode 0
#guard ([(-3/2),1/3,2] : List ℚ).prod == -1
#guard ([] : List ℚ).prod == 1
end
section
open Polylog Polylog.Exact.ScoreBits
#guard best (fun _ => 0) 0 == 0
#guard best (fun _ => 0) 3 == 0
#guard best (fun i => if i = 0 then 1 else -1) 3 == 1
#guard minimal (fun i => if i = 0 then 1 else -1) 3 2
#guard !(minimal (fun i => if i = 0 then 1 else -1) 3 0)
end
section
open Polylog Polylog.Exact.ScoreBits
private def uniformRank (_ _ : ℕ) := 0
private def zeroWeight (_ : ℕ) : ℚ := 0
#guard chooseRanks ∅ 3 2 uniformRank [1,1,2] zeroWeight zeroWeight == [(1,16),(1,16),(2,16)]
#guard chooseRanks ∅ 0 0 uniformRank [4] zeroWeight zeroWeight == [(4,0)]
#guard decision ∅ 4 0 uniformRank zeroWeight zeroWeight [] [] 0 == 0
end
section
open Polylog.Exact.ScoreBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard rankRoom 0 == 1
#guard rankRoom 1 == 29
#guard discardPrefix (initialRanks [true,false]) == []
#guard extractPrefix (initialRanks [true,false]) == [true,false]
end

#print axioms Polylog.Exact.ScoreBits.indicator_eq
#print axioms Polylog.Exact.ScoreBits.boundary_eq
#print axioms Polylog.Exact.ScoreBits.factorWord_eq
#print axioms Polylog.Exact.ScoreBits.eighth_eq
#print axioms Polylog.Exact.ScoreBits.weightAt_eq
#print axioms Polylog.Exact.ScoreBits.shift_eq
#print axioms Polylog.Exact.ScoreBits.range_sum
#print axioms Polylog.Exact.ScoreBits.coefficient_eq
#print axioms Polylog.Exact.ScoreBits.rankRows_ok
#print axioms Polylog.Exact.ScoreBits.fixed_eq
#print axioms Polylog.Exact.ScoreBits.future_eq
#print axioms Polylog.Exact.ScoreBits.sideFactor_eq
#print axioms Polylog.Exact.ScoreBits.rowCost_eq
#print axioms Polylog.Exact.ScoreBits.evaluate_eq
#print axioms Polylog.Exact.ScoreBits.initial_score
#print axioms Polylog.Exact.ScoreBits.sweepIndex_eq
#print axioms Polylog.Exact.ScoreBits.candidate_eq
#print axioms Polylog.Exact.ScoreBits.tentative_eq
#print axioms Polylog.Exact.ScoreBits.testOffset_eq
#print axioms Polylog.Exact.ScoreBits.selects
#print axioms Polylog.Exact.ScoreBits.room
#print axioms Polylog.Exact.ScoreBits.chooseList_eq
#print axioms Polylog.Exact.ScoreBits.sweep_eq

section
open Polylog Polylog.Exact.ScoreBits
#guard eighth (Nat.bits 7) == []
#guard eighth (Nat.bits 8) == [true]
#guard factor true 5 4 == 4
#guard factor false 5 4 == 0
#guard factor true 4 4 == 1
#guard massAt true 0 2 7 == 0
#guard massAt false 9 0 8 == 2
end
section
open Polylog.Exact.ScoreBits
open Polylog
#guard massAt true 1 0 1 == 4
#guard massAt false 1 0 1 == 0
#guard massAt true 1 0 2 == 0
#guard massAt false 1 1 8 == 1
end
section
open Polylog Polylog.Exact.ScoreBits
private def uniformTwo (_ : ℕ) : ℚ := 2
private def sampleRanks (i v : ℕ) := i + v
#guard column sampleRanks uniformTwo bump [(3,2)] 0 == 8
#guard column sampleRanks uniformTwo below [(3,2)] 0 == 0
#guard column sampleRanks uniformTwo bump [] 0 == 2
#guard score ({0} : Finset ℕ) 1 0 sampleRanks [1] uniformTwo uniformTwo == 8
end
section
open Polylog Polylog.Exact.ScoreBits
private def singletonTest (_ _ : ℕ) := 0
private def seedWeight (_ : ℕ) : ℚ := 1
#guard sweep ∅ 0 singletonTest [3] seedWeight (1/8) 0 == [(3,0)]
#guard sweep {0} 2 singletonTest [3,3] seedWeight 0 2 == [(3,0),(3,0)]
#guard sweep {0} 1 singletonTest [] seedWeight (1/8) 1 == []
end

#print axioms Polylog.Exact.ScoreBits.sweep_clocks
#print axioms Polylog.Exact.ScoreBits.ledger_clocks
#print axioms Polylog.Exact.ScoreBits.rateWord_eq
#print axioms Polylog.Exact.ScoreBits.timer_eq
#print axioms Polylog.Exact.ScoreBits.cellAt_eq
#print axioms Polylog.Exact.ScoreBits.ledgerPower_eq
#print axioms Polylog.Exact.ScoreBits.balance_eq
#print axioms Polylog.Exact.ScoreBits.coefficients_eq
#print axioms Polylog.Exact.ScoreBits.populate_ok
#print axioms Polylog.Exact.ScoreBits.allocate_eq
#print axioms Polylog.Exact.DialBits.retained_eq
#print axioms Polylog.Exact.DialBits.amount_eq
#print axioms Polylog.Exact.DialBits.slotWord_eq

section
open Polylog Polylog.Work Polylog.Exact.ScoreBits
#guard discount 1 == 1/16
#guard discount 4 == 1/64
#guard (chooseScale 0 1).P == 0
#guard (chooseScale 1 1).P == 800
end
section
open Polylog
#guard credit 1 0 0 == 1
#guard credit 1 1 0 == 4
#guard credit 1 1 1 == 15/4
#guard credit 2 0 2 == (31/32)^2
end
section
open Polylog
private def zeroRank (_ _ : ℕ) := 0
private def noCharges (_ : ℕ) := 0
#guard schedule ∅ zeroRank [2,3] noCharges noCharges 0 1 == [(2,0),(3,0)]
#guard schedule {1} zeroRank [] noCharges noCharges 0 1 == []
end
section
open Polylog.Exact.PadBits
#guard lightRows (∅ : Finset ℕ) (fun _ => 0) 1 4 2 0 == [∅,∅,∅,∅]
#guard lightRows ({0} : Finset ℕ) (fun _ => 1/8) (1/24) 2 1 0 == [∅]
#guard lightRows ({0} : Finset ℕ) (fun _ => 1/8) (1/24) 2 1 4 == [{0},∅]
end

#print axioms Polylog.Exact.DialBits.reached_eq
#print axioms Polylog.Exact.DialBits.lower_eq
#print axioms Polylog.Exact.DialBits.upper_eq
#print axioms Polylog.Exact.DialBits.middle_eq
#print axioms Polylog.Exact.DialBits.indexOf_eq
#print axioms Polylog.Exact.RadialBits.matchesLabel_eq
#print axioms Polylog.Exact.RadialBits.matchFirst
#print axioms Polylog.Exact.RadialBits.useDefault_eq
#print axioms Polylog.Exact.RadialBits.witness_eq
#print axioms Polylog.Exact.RadialBits.closeOld_eq
#print axioms Polylog.Exact.RadialBits.farOld_eq
#print axioms Polylog.Exact.RadialBits.nearPoint_eq
#print axioms Polylog.Exact.RadialBits.classify_eq
#print axioms Polylog.Exact.RadialBits.state_ok
#print axioms Polylog.Exact.RadialBits.pool_eq
#print axioms Polylog.Exact.DialBits.gauge_ok
#print axioms Polylog.Exact.DialBits.bookCoord_eq
#print axioms Polylog.Exact.DialBits.represents_book
#print axioms Polylog.Exact.DialBits.bookRank_eq
#print axioms Polylog.Exact.DialBits.beforeHalf_eq

section
open Polylog.Exact.DialBits
open OAI.MetricKMedianRecovery.BitMachine.BinaryRational (encode)
#guard reached 0 (Nat.bits 4) (Nat.bits 1) (encode (3/16))
#guard !(reached 1 (Nat.bits 4) (Nat.bits 1) (encode (3/16)))
#guard reached 1 (Nat.bits 4) (Nat.bits 1) (encode (7/32))
#guard !(reached 2 (Nat.bits 4) (Nat.bits 1) (encode (7/32)))
#guard reached 2 (Nat.bits 4) (Nat.bits 1) (encode (1/4))
end
section
open Polylog.Fund
open Polylog.Exact.RadialBits
#guard rep [2,0,1,1] {0,1} (fun _ => 0) 2 == (0 : ℕ)
#guard rep [2,1,0] {0,1} (fun _ => 0) 2 == (1 : ℕ)
#guard rep [2,0,1] ∅ (fun _ => 0) 3 == (3 : ℕ)
#guard useDefault [true] [true] == []
#guard useDefault [] [true] == [true]
end
section
open Polylog.Exact.RadialBits
open OAI.MetricKMedianRecovery.BitMachine.BinaryRational (encode)
#guard closeOld (encode 16384) (encode 1)
#guard farOld (encode 327680) (encode 65531)
#guard !(farOld (encode 327680) (encode 65530))
#guard !(nearPoint (encode 4) (encode 1))
#guard nearPoint (encode 4) (encode (9/10))
end
section
open Polylog Polylog.Windows
private def twoWindows : Windows ℚ Unit where
  y _ v := v
  start _ j := 1/8+(j : ℚ)/8
  width := 1/24
  count := 2
  pos := by norm_num
  space := by
    intro _ j k lt lim
    have a : j = 0 := by omega
    have b : k = 1 := by omega
    norm_num [a,b]
#guard twoWindows.rank () 0 == 0
#guard twoWindows.rank () (1/8) == 1
#guard twoWindows.rank () (1/4) == 2
#guard !Polylog.Exact.WindowLogic.middle twoWindows ((),0) (3/16)
end

#print axioms Polylog.Exact.DialBits.Ready.read
#print axioms Polylog.Exact.DialBits.column_eq
#print axioms Polylog.Exact.DialBits.supply
#print axioms Polylog.Exact.DialBits.selectWindows_eq
#print axioms Polylog.Exact.DialBits.ordinal_injective
#print axioms Polylog.Exact.DialBits.counters_eq
#print axioms Polylog.Exact.DialBits.opponent_eq
#print axioms Polylog.Exact.DialBits.assemble_eq
#print axioms Polylog.Exact.DialBits.ready_of_build
#print axioms Polylog.Exact.Induced.log_nonneg
#print axioms Polylog.Exact.Induced.level_log
#print axioms Polylog.Exact.Induced.factor_pos
#print axioms Polylog.Exact.Induced.natural_log_bound
#print axioms Polylog.Exact.Induced.natural_approximation
#print axioms Polylog.Exact.Output.read_encoded
#print axioms Polylog.Exact.Output.decode_extended
#print axioms Polylog.Exact.Output.decode_result
#print axioms Polylog.Exact.Output.from_interpreters

section
open Polylog.Exact.DialBits
open Polylog.Exact.Compile
#guard board Nat.bits Nat.bits [] == []
#guard board Nat.bits Nat.bits [0,0,1] ==
  listKey (duo Nat.bits Nat.bits) [(0,0),(0,0),(1,1)]
end
section
open Polylog.Exact.DialBits
#guard (List.finRange 0).map ordinal == []
#guard (List.finRange 3).map ordinal == [Nat.bits 0,Nat.bits 1,Nat.bits 2]
end
section
open Polylog
#guard Graph.level 0 == 0
#guard Graph.level 1 == 1
#guard Graph.level 8 == 4
#guard Graph.level 9 == 5
end
section
open Polylog.Exact.ScoreBits
open Polylog.Exact.Compile
#guard cellAt (Nat.bits 1) (listKey Nat.bits [0,5,0]) == Nat.bits 5
#guard cellAt (Nat.bits 2) (listKey Nat.bits [0,5,0]) == []
#guard cellAt (Nat.bits 0) (listKey Nat.bits [0]) == []
end

#print axioms Polylog.Exact.DialBits.clipped_eq
#print axioms Polylog.Exact.DialBits.ranges_eq
#print axioms Polylog.Exact.DialBits.catalogRow_ok
#print axioms Polylog.Exact.DialBits.atPair_eq
#print axioms Polylog.Exact.DialBits.rawRow_ok
#print axioms Polylog.Exact.DialBits.fillOne_eq
#print axioms Polylog.Exact.DialBits.fillRows_ok
#print axioms Polylog.Exact.WindowLogic.free_mode
#print axioms Polylog.Exact.WindowLogic.child_book
#print axioms Polylog.Exact.WindowLogic.rep_in_set
#print axioms Polylog.Exact.WindowLogic.result_book
#print axioms Polylog.Exact.WindowLogic.side_book
#print axioms Polylog.Exact.CounterBits.splitRows_eq
#print axioms Polylog.Exact.CounterBits.previous_eq
#print axioms Polylog.Exact.CounterBits.refresh_eq

section
open Polylog.Exact.DialBits
open Polylog.Exact.Compile
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard items (ranges 3 2) == [true,true,true]
#guard accum (ranges 8 1) == []
#guard accum (ranges 10 1) == listKey Nat.bits [0,1]
#guard context (ranges 3 2) == Nat.bits 2
end
section
open Polylog.Exact.DialBits
open Polylog.Exact.Compile
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
private def catalogDirectorySample :=
  folder [false] [] [true] [true,true] [false,true] [true] [] [true,false] []
#guard items (items catalogDirectorySample) == [false]
#guard items (context catalogDirectorySample) == [true,true]
#guard accum catalogDirectorySample == pairBits ([true,false],[])
end
section
open Polylog.Fund
#guard rep [] ({1,3} : Finset ℕ) (fun _ => 0) 3 == 3
#guard rep [2,1,3] ({1,3} : Finset ℕ) (fun _ => 0) 3 == 1
#guard rep [2,1,3] ({1,3} : Finset ℕ) id 3 == 3
end
section
open Polylog.Exact.CounterBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard splitRows [] == pairBits ([],[])
#guard splitRows (WordList.cons (pairBits ([],[true])) []) ==
  pairBits (WordList.cons [] [],WordList.cons [true] [])
#guard splitRows (WordList.cons (pairBits ([false],[])) (WordList.cons (pairBits ([true],[])) [])) ==
  pairBits (WordList.cons [false] (WordList.cons [true] []),WordList.cons [] (WordList.cons [] []))
end

#print axioms Polylog.Exact.CounterBits.across_eq
#print axioms Polylog.Exact.CounterBits.low_ok
#print axioms Polylog.Exact.CounterBits.upper_ok
#print axioms Polylog.Exact.CounterBits.middle_ok
#print axioms Polylog.Exact.CounterBits.past_ok
#print axioms Polylog.Exact.CounterBits.length_bits
#print axioms Polylog.Exact.CounterBits.survives_eq
#print axioms Polylog.Exact.CounterBits.earns_eq
#print axioms Polylog.Exact.CounterBits.touches_eq
#print axioms Polylog.Exact.CounterBits.augment_eq
#print axioms Polylog.Exact.CounterBits.choose_bits
#print axioms Polylog.Exact.CounterBits.row_post
#print axioms Polylog.Exact.CounterBits.payOne_eq
#print axioms Polylog.Exact.CounterBits.charge_eq
#print axioms Polylog.Exact.CounterBits.child_eq
#print axioms Polylog.Exact.CounterBits.shared_eq
#print axioms Polylog.Exact.CounterBits.childSet_eq
#print axioms Polylog.Exact.CounterBits.domainAt_eq

section
open Polylog.Exact.CounterBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
private def sampleEdgeFields := fields [] [false] [true] [true,true]
#guard items (extractPrefix sampleEdgeFields) == []
#guard context (extractPrefix sampleEdgeFields) == [false]
#guard accum (extractPrefix sampleEdgeFields) == [true]
#guard discardPrefix sampleEdgeFields == [true,true]
end
section
open Polylog.Exact.CounterBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard augment (pairBits (Nat.bits 0,Nat.bits 1)) (Nat.bits 0) (Nat.bits 0) ==
  pairBits (Nat.bits 0,Nat.bits 1)
#guard augment (pairBits (Nat.bits 7,Nat.bits 3)) (Nat.bits 2) (Nat.bits 1) ==
  pairBits (Nat.bits 9,Nat.bits 4)
end
section
open Polylog Polylog.Exact.CounterBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
private def sampleCredit : Ledger Unit := ⟨fun _ => 1,fun _ => 2⟩
#guard row sampleCredit () == pairBits (Nat.bits 1,Nat.bits 2)
#guard row (Ledger.start : Ledger Unit) () == pairBits ([],[])
end
section
open Polylog Polylog.Windows Polylog.Exact.CounterBits
private def testCommonPivot : Pivot Unit :=
  ⟨(),4,fun _ _ => 0,fun _ _ => 0,id,fun _ => false⟩
private def testCommonBands : Windows Unit Unit :=
  ⟨fun _ _ => 1,fun _ _ => 1,1,0,by decide,by intro i j k _ h; exact (Nat.not_lt_zero k h).elim⟩
#guard common testCommonPivot testCommonBands [] {()} == {()}
#guard common testCommonPivot testCommonBands [((),0)] ∅ == ∅
end

#print axioms Polylog.Exact.ReadBits.newCode_eq
#print axioms Polylog.Exact.ReadBits.key_injective
#print axioms Polylog.Exact.ReadBits.supplies_window
#print axioms Polylog.Exact.ReadBits.tableRecorded
#print axioms Polylog.Exact.ReadBits.run_windows
#print axioms Polylog.Exact.ReadBits.target_eq
#print axioms Polylog.Exact.ReadBits.cachedAt_eq
#print axioms Polylog.Exact.ReadBits.gateTest_eq
#print axioms Polylog.Exact.ReadBits.perKey_eq
#print axioms Polylog.Exact.ReadBits.resolve_eq
#print axioms Polylog.Exact.ReadBits.passesSide_eq
#print axioms Polylog.Exact.ReadBits.answerSide_eq

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard newCode [] [] [] == [true,false,false]
#guard newCode (Nat.bits 5) [true] (pairBits (Nat.bits 0,Nat.bits 1)) ==
  true :: pairBits (Nat.bits 5,pairBits ([true],pairBits (Nat.bits 0,Nat.bits 1)))
end
section
open Polylog.Exact.ReadBits
open Polylog.Exact.DialBits
open Polylog.Exact.Compile
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard duo ordinal Nat.bits ((0 : Fin 1),0) == pairBits ([],[])
#guard duo ordinal Nat.bits ((1 : Fin 2),2) == pairBits (Nat.bits 1,Nat.bits 2)
end
section
open Polylog.Exact.ReadBits
#guard !gateTest false false true true true
#guard gateTest true false true false false
#guard !gateTest true true true false true
#guard gateTest true true false false true
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
#guard resolve (pack [] [true] [false]) false
#guard !resolve (pack [] [false] [false]) true
#guard !resolve (pack [] [true] [true]) false
#guard resolve (pack [] [true] [true]) true
end

#print axioms Polylog.Exact.ReadBits.chosen_eligible
#print axioms Polylog.Exact.ReadBits.read_chosen
#print axioms Polylog.Exact.ReadBits.opponentsAt_eq
#print axioms Polylog.Exact.ReadBits.splitBatch_run
#print axioms Polylog.Exact.ReadBits.posted_run
#print axioms Polylog.Exact.ReadBits.actOn_run
#print axioms Polylog.Exact.ReadBits.fresh_ordinal
#print axioms Polylog.Exact.ReadBits.read_pick
#print axioms Polylog.Exact.ReadBits.selected_run

section
open Polylog.Exact.OppBits
#guard matching [(3,4),(1,5),(3,2)] 3 == [4,2]
#guard matching [(3,4),(1,5),(3,2)] 2 == []
#guard matching [(1,0),(1,0)] 1 == [0,0]
end
section
open Polylog.Exact.ReadBits
#guard replaceValue (fun _ => []) [true,false,true] == [true,false,true]
#guard replaceValue (fun _ => [true]) (valueWord [] [true,false]) ==
  valueWord [true] [true,false]
end
section
open Polylog.Exact.ReadBits
open Polylog.Fund
#guard newTicket 3 2 ((1 : Fin 4),0) == Ticket.window 3 2 1 0
#guard newTicket 0 0 ((0 : Fin 1),2) == Ticket.window 0 0 0 2
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
private def selectedTripleExample := pairBits ([],pairBits ([false,true],[true]))
#guard pickLevel selectedTripleExample == []
#guard pickCenter selectedTripleExample == [false,true]
#guard pickAnchor selectedTripleExample == [true]
end

#print axioms Polylog.Exact.ReadBits.uniform_reads
#print axioms Polylog.Exact.ReadBits.endpoints_compact
#print axioms Polylog.Exact.ReadBits.readEnds_eq
#print axioms Polylog.Exact.ReadBits.read_selected
#print axioms Polylog.Exact.ReadBits.localSetAt_eq
#print axioms Polylog.Exact.ReadBits.cabinet_eq
#print axioms Polylog.Exact.ReadBits.selectedRows_ok
#print axioms Polylog.Exact.ReadBits.readExceptions_eq
#print axioms Polylog.Exact.ReadBits.compass_ok
#print axioms Polylog.Exact.ReadBits.selectedPivot_ok
#print axioms Polylog.Exact.ReadBits.executeTurn_eq
#print axioms Polylog.Exact.ReadBits.turn_ready
#print axioms Polylog.Exact.ReadBits.uniform_turn

section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
#guard endpoints (WordList.encode [[true]]) == pairBits ([true],[true])
#guard endpoints (WordList.encode [[],[true],[false]]) == pairBits ([],[false])
#guard endpoints (WordList.encode [[false],[]]) == pairBits ([false],[])
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
private def selectedReportExample := pairBits ([false],pack [] [true] (WordList.encode [[true],[false],[]]))
#guard extractPrefix (readEnds selectedReportExample) == [true]
#guard discardPrefix (readEnds selectedReportExample) == []
end
section
open Polylog.Exact.RadialBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
private def pivotStateExample := state [] [true] [false] [false,true] [true,false] [] [true,true]
#guard context pivotStateExample == [false,true]
#guard context (accum pivotStateExample) == []
#guard accum (accum pivotStateExample) == [true,true]
end
section
open Polylog.Exact.ReadBits
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
private def selectedMoveExample := moveInput (shared [] [false] [true]) [false,true] [true,false] []
#guard context selectedMoveExample == [false,true]
#guard extractPrefix (accum selectedMoveExample) == [true,false]
#guard discardPrefix (accum selectedMoveExample) == []
end

#print axioms Polylog.Exact.Output.clock_budget
#print axioms Polylog.Exact.Output.approximation
#print axioms Polylog.Exact.Output.finite_machine
#print axioms Polylog.Exact.Output.entry_height
#print axioms Polylog.Exact.Output.height_of_weights
#print axioms Polylog.Exact.Output.cubic_input
#print axioms Polylog.Exact.Output.input_size
#print axioms Polylog.Exact.Output.graph_clock
#print axioms Polylog.Exact.Output.time_by_size
#print axioms Polylog.Exact.Output.label_classes
#print axioms Polylog.Exact.Output.feasible_iff_no_loops
#print axioms Polylog.Exact.Output.against_labels
#print axioms Polylog.Exact.Output.against_partition
#print axioms Polylog.Exact.Output.exactPairs_iff
#print axioms Polylog.Exact.Output.perfect_output
#print axioms Polylog.Exact.Output.ordinary_log
#print axioms Polylog.Exact.Output.competitive_of_correct
#print axioms Polylog.Exact.Output.conventional_bound
#print axioms Polylog.Exact.Output.general_graph
#print axioms Polylog.Exact.Output.binary_algorithm

section
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
private def bitTransportExample (w : List Bool) := w.map (Equiv.refl Bool).invFun
#guard bitTransportExample [] == []
#guard bitTransportExample [true,false,true,false] == [true,false,true,false]
end
section
open Polylog.Exact.ScaleInput
#guard graphBound 0 7 == 0
#guard graphBound 1 0 == 202
#guard graphBound 2 3 == 2604
end
section
open Polylog
private def twoPointExample : Graph ℕ where
  verts := {3,5}
  pos u v := if u = v then 0 else 2
  neg _ _ := 0
  hard _ _ := False
  pos_nn _ _ := by split <;> norm_num
  neg_nn _ _ := le_rfl
#guard twoPointExample.load (fun _ => 0) 3 == 0
#guard twoPointExample.load id 5 == 2
#guard twoPointExample.load (fun u => u % 2) 5 == 0
end
section
open Polylog Polylog.Exact.Output
private def asymmetricExample : Graph ℕ where
  verts := {0,2,4}
  pos u v := if u = 2 ∧ v = 4 then 3/2 else 0
  neg u v := if u = 0 ∧ v = 2 then 7/4 else 0
  hard u v := u = 0 ∧ v = 4
  pos_nn _ _ := by split <;> norm_num
  neg_nn _ _ := by split <;> norm_num
#guard asymmetricExample.load id 2 == 3/2
#guard asymmetricExample.load (fun _ => 1) 0 == 7/4
#guard asymmetricExample.load (fun i => if i = 0 then 0 else 1) 2 == 0
#guard weightBits asymmetricExample == 3
end
