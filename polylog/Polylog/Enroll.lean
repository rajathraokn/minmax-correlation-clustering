import Polylog.Restart
import Polylog.Assemble

/-! Actual anchor pairs provide the query domains. The order is
computed from the epoch's vertex list. Empty tables require no branches. -/
namespace Polylog.Anchor.Table
open Finset Shared
variable {V : Type} [DecidableEq V] (A : Table V) (F : Scene V)
    {G : Graph V} {B : ℚ}

abbrev PairId := ↥(A.pairs F)

def pairOrder : List (A.PairId F) :=
  ((F.order.product F.order).filterMap fun q =>
    if h : q ∈ A.pairs F then some (⟨q,h⟩ : A.PairId F) else none).dedup

variable {F} (p : F.Valid G B)
include p

theorem covers (i : A.PairId F) : i ∈ A.pairOrder F := by
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp i.property).1
  apply List.mem_dedup.mpr
  apply List.mem_filterMap.mpr
  exact ⟨i.val,List.mem_product.mpr ⟨(p.ord _).mpr (p.info l).1,(p.ord _).mpr
    (p.info r).1⟩,dite_eq_left i.property⟩

def issue (i : A.PairId F) : Query V :=
  ⟨F.A i.val.1,F.A i.val.2,
    (p.info (mem_product.mp (mem_filter.mp i.property).1).1).2.2.2,
    (p.info (mem_product.mp (mem_filter.mp i.property).1).2).2.2.2⟩

variable (K : A.PairId F → System V) (n : A.PairId F → ℕ)

def packet : Packet V (A.PairId F) :=
  ⟨A.issue p,K,n,A.pairOrder F⟩

theorem valid_packet {Z : Finset V} (sub : F.Y₀ ⊆ Z)
    (ok : ∀ i, Built G B Z (K i) (n i)) :
    (A.packet p K n).Valid G B Z := by
  refine ⟨A.covers p,List.nodup_dedup _,?_,?_,ok⟩
  · intro i
    exact (p.info (mem_product.mp (mem_filter.mp i.property).1).1).2.1.trans sub
  · intro i
    exact (p.info (mem_product.mp (mem_filter.mp i.property).1).2).2.1.trans sub

theorem progress {Z : Finset V} {parent : System V} {d : Matrix V}
    (sub : F.Y₀ ⊆ Z) (ok : ∀ i, Built G B Z (K i) (n i))
    (failed : ¬Joint (A.issue p) K (Basic G B Z 1) F.Y₀ F.d₀ (F.radius/4096) F.b)
    (feasible : Basic G B Z 1 d) (kept : (A.packet p K n).transfer parent 1 d) :
    ¬F.Near d :=
  p.forced_restart (A := A) (A.valid_packet p K n sub ok)
    (fun i => ⟨_,_,i.property,rfl,rfl⟩) failed feasible kept

/-- No need to assume a separate positive budget for the retry. -/
theorem must_leave {Z Y : Finset V} {parent : System V} {d : Matrix V} {k : ℕ}
    (sub : F.Y₀ ⊆ Z) (grow : Z ⊆ Y)
    (base : Built G B Y parent k) (ok : ∀ i, Built G B Z (K i) (n i))
    (failed : ¬Joint (A.issue p) K (Basic G B Z 1) F.Y₀ F.d₀ (F.radius/4096) F.b)
    (kept : (A.packet p K n).transfer parent 1 d) : ¬F.Near d :=
  A.progress p K n sub ok failed
    (((A.valid_packet p K n sub ok).built_transfer base grow).basic kept |>.restrict grow) kept

end Polylog.Anchor.Table
