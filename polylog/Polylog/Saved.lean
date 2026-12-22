import Polylog.Past

/-! Every remembered failure refers to a real edit at a known time.
An overwrite at another address leaves the old witness intact. -/
namespace Polylog.Fund.Lookup
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)}
    {J : Shelf V} {L : EventLog V} (h : Generated G b k d J L)
include h

theorem Generated.saved {a : Route} {j : ℕ} {v : Receipt V} (get : J (a,j) = some v) :
    let key := Route.owner (chooseScale G.verts.card b) a
    ∃ i < L.length, Writes G b k d L i key v.domain ∧
      L.past (i+1) = (L.past i).save key v.tree := by
  induction h with
  | start => contradiction
  | @next K R x addr r u t prev req hit valid loc fail step ih =>
    by_cases same : (a,j) = (u.data.route,t)
    · rw [Shelf.store,same,Function.update_self] at get
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      cases Option.some.inj get
      let S := R.save u.owner (u.patch j)
      have endEq : S.past (R.length+1) = S := by
        change S.past S.length = S
        rw [EventLog.past,Nat.sub_self,List.drop_zero]
      have prior : S.past R.length = R := by
        rw [EventLog.past_save _ _ _ le_rfl,EventLog.past,Nat.sub_self,List.drop_zero]
      refine ⟨R.length,Nat.lt_succ_self _,?_,?_⟩
      · unfold Writes
        rw [prior,endEq]
        exact ⟨K,x,addr,r,u,j,prev,req,hit,valid,loc,fail,rfl,rfl,rfl⟩
      · rw [prior,endEq]
        rfl
    · rw [Shelf.store,Function.update_of_ne same] at get
      obtain ⟨i,hi,w,eq⟩ := ih get
      refine ⟨i,Nat.lt_succ_of_lt hi,?_,?_⟩
      · unfold Writes
        rw [EventLog.past_save _ _ _ hi.le,EventLog.past_save _ _ _ (Nat.succ_le_of_lt hi)]
        exact w
      · rw [EventLog.past_save _ _ _ hi.le,EventLog.past_save _ _ _ (Nat.succ_le_of_lt hi)]
        exact eq

end Polylog.Fund.Lookup
