import Polylog.Machine

namespace Polylog.Fund.Machine
open Finset Anchor Shared
variable {V : Type} [DecidableEq V] (M : Machine V)

/-- The finite child programs can be reused on any requested subset. -/
structure Children (P : Plan V) : Prop where
  old : ∀ j, M.T.active j → j < M.T.m →
    ∀ X ⊆ (M.A j).exceptions (M.T.F j), X ⊆ M.T.Y → X.Nonempty →
      Program P (M.old j X) (reserve X (2^(M.T.m-(j+1)))) X M.T.d
        ((M.T.F j).radius/65536)
  new : ∀ j, M.T.active j → ∀ c ∈ (M.T.F j).anchors,
    ((M.T.F j).localSet c).card ≤ (M.A j).s →
    let F := M.T.F j
    let A := M.A j
    let W := A.bank F c
    ∀ i : Table.Index F c × ℕ, i.2 < W.count → W.H*(W.domain (A.exceptions F) i).card ≤ W.s →
      ∀ X ⊆ W.domain (A.exceptions F) i,
        Program P (M.new j c ((opponents F c).get i.1) i.2 X) (reserve X P.R) X
          (A.metric A.N (Table.pair F c i.1)) (W.width/4)

variable {M} {P : Plan V} {U Z : Finset V} (h : M.Valid P) (sub : U ⊆ M.T.Y)
    (jobs : M.Children P)
include h sub jobs

set_option maxHeartbeats 900000 in
theorem Valid.dispatch {f : Slot → V → ℕ} (old : OldSmall (M.record P U) f)
    (zu : Z ⊆ U) (ne : Z.Nonempty) :
    Dispatch P (Program P) (M.record P U) f Z ((M.record P U).step f Z) := by
  obtain ⟨j,x,c,found,pick⟩ := Series.select_spec h.series (zu.trans sub) ne
  let F := M.T.F j
  let A := M.A j
  let X := M.domain U j
  let r := rep M.T.order X (f j)
  let J := A.family F x c r
  have live := pick.live
  have table := h.table _ live
  have reg : (F.localSet c).card ≤ A.s := by
    change ((M.T.F j).localSet c).card ≤ (M.A j).s
    rw [h.capacity _ live]
    exact pick.count
  have zm : Z ⊆ F.Y := by
    change Z ⊆ (M.T.F j).Y
    rw [h.series.set _ live]
    exact zu.trans sub
  have xsub (v) (hv : v ∈ X) : v ∈ M.T.Y := sub (mem_inter.mp hv).1
  have oldMem (u) (hu : u ∈ Z) (e : u ∈ A.exceptions F) : j ∈ M.oldList U ∧ u ∈ X := by
    have mem : u ∈ X := mem_inter.mpr ⟨zu hu,e⟩
    exact ⟨old_iff.mpr ⟨live,u,mem⟩,mem⟩
  have answer (u) (hu : u ∈ Z) (e : u ∈ A.exceptions F) :
      r u ∈ F.Y ∧ F.d u (r u) ≤ F.radius/65536 := by
    obtain ⟨used,ux⟩ := oldMem u hu e
    obtain ⟨v,hv,eq,hit⟩ := first_spec (f := f j) ux (h.series.ord u (xsub u ux))
    have cheap : M.T.d u v < F.radius/65536 := old j used u ux v hv eq.symm
    have same : r u = v := by simp [r,rep,hit]
    rw [same]
    change v ∈ (M.T.F j).Y ∧ (M.T.F j).d u v ≤ _
    rw [h.series.set _ live,h.series.metric _ live]
    exact ⟨xsub v hv,cheap.le⟩
  have prep := table.prepare zm pick.dense pick.center pick.anchor pick.near reg answer
  have tests : (List.finRange (opponents F c).length).length ≤ P.G.verts.card^2 := by
    rw [List.length_finRange]
    have le := (opponents_spec table.old c).2
    rw [h.series.set _ live] at le
    exact le.trans ((card_le_card h.verts).trans (by nlinarith))
  simp only [record,found]
  refine Dispatch.playAt (F := F) (J := J) (A := A.bank F c) (y := A.values F c)
    (E := A.exceptions F) (i := j) (fun u hu => h.series.ord _ (sub hu))
    (mem_used.mpr live) (h.series.metric _ live) rfl ?_ live.1 (h.radius _ live)
    prep (table.snapshot reg) (h.slots _ live) (h.padded _ live)
    List.mem_finRange tests (jobs.new j live c pick.anchor reg)
  intro u hu ex
  obtain ⟨used,mem⟩ := oldMem u hu (of_decide_eq_true ex)
  exact ⟨used,mem,rfl⟩

theorem Valid.compile : Program P (M.record P U).run (reserve U (2^M.T.m)) U M.T.d M.τ := by
  refine Program.node (D := M.record P U) (children := Program P)
    ⟨h.size,h.depth,h.scale,h.bundle sub,?_,fun _ hi => h.depth_lt hi,
      fun _ _ => inter_subset_left,?_,fun _ f _ => h.dispatch sub jobs f⟩
    (fun _ _ _ _ _ child => child)
  · exact List.Nodup.filter _ List.nodup_range
  · intro j hj
    obtain ⟨live,ne⟩ := old_iff.mp hj
    exact jobs.old j live (h.depth_lt hj) _ inter_subset_right
      (inter_subset_left.trans sub) ne

end Polylog.Fund.Machine



