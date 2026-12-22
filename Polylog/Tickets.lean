import Polylog.Blueprint
import Mathlib.Data.List.Nodup

/-! A parent computes the full domain of each child before extraction.
The opponent number is its position in the duplicate-free list. -/
namespace Polylog.Fund
open Anchor Shared Finset
variable {V : Type}

structure Request (V : Type) where
  k : ℕ
  m : ℕ
  Y : Finset V
  d : Matrix V
  τ : ℚ

inductive Ticket (V : Type)
  | old (j : ℕ)
  | window (j : ℕ) (c : V) (q w : ℕ)
  deriving DecidableEq

namespace Request
def small (r : Request V) := ∀ u ∈ r.Y, ∀ v ∈ r.Y, r.d u v < r.τ
instance (r : Request V) : Decidable r.small := by unfold small; infer_instance

variable [DecidableEq V]
def accepts (r : Request V) (P : Plan V) (a : Blueprint V) :=
  Blueprint.Checked P a r.m r.Y r.d r.τ
end Request

namespace Page
variable [DecidableEq V] (D : Page V)

def oldRequest (j : ℕ) : Request V :=
  ⟨(D.A j).K,D.T.m-(j+1),(D.A j).exceptions (D.T.F j) ∩ D.T.Y,
    D.T.d,(D.T.F j).radius/65536⟩

def windowRequest (P : Plan V) (j : ℕ) (c : V) (i : Table.Index (D.T.F j) c × ℕ) :
    Request V :=
  let F := D.T.F j
  let A := D.A j
  let W := A.bank F c
  ⟨W.s/W.H,P.J,W.domain (A.exceptions F) i,A.metric A.N (Table.pair F c i.1),W.width/4⟩

def request (P : Plan V) : Ticket V → Request V
  | .old j => D.oldRequest j
  | .window j c q w =>
    if h : q < (opponents (D.T.F j) c).length then
      D.windowRequest P j c (⟨q,h⟩,w) else D.oldRequest j

theorem request_window (P : Plan V) (j : ℕ) (c : V) (i : Table.Index (D.T.F j) c × ℕ) :
    D.request P (.window j c i.1.val i.2) = D.windowRequest P j c i := by
  rw [request,dite_eq_left i.1.isLt]

def fits (j : ℕ) (c : V) (i : Table.Index (D.T.F j) c × ℕ) : Prop :=
  let A := D.A j
  let F := D.T.F j
  let W := A.bank F c
  W.H*(W.domain (A.exceptions F) i).card ≤ W.s

instance (j : ℕ) (c : V) (i : Table.Index (D.T.F j) c × ℕ) : Decidable (D.fits j c i) := by
  unfold fits
  infer_instance

def windows (j : ℕ) (c : V) :=
  let F := D.T.F j
  let A := D.A j
  let W := A.bank F c
  let l := (List.finRange (opponents F c).length).product (List.range W.count)
  (l.filter (fun i => decide (D.fits j c i))).map fun i =>
    Ticket.window j c i.1.val i.2

def ticketsAt (j : ℕ) :=
  let F := D.T.F j
  let centers := F.order.filter (fun c =>
    decide (c ∈ F.anchors ∧ (F.localSet c).card ≤ (D.A j).s))
  (if j < D.T.m then [Ticket.old j] else []) ++ centers.dedup.flatMap (D.windows j)

def tickets := ((List.range (D.T.m+1)).filter (fun j => decide (D.T.active j))).flatMap
  D.ticketsAt

theorem at_iff (t : Ticket V) :
    t ∈ D.tickets ↔ ∃ j, D.T.active j ∧ t ∈ D.ticketsAt j := by
  simp only [tickets,List.mem_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun ⟨j,h,m⟩ => ⟨j,h.2,m⟩,
    fun ⟨j,h,m⟩ => ⟨j,⟨Nat.lt_succ_of_le h.1,h⟩,m⟩⟩

theorem old_mem {j : ℕ} (a : D.T.active j) (lt : j < D.T.m) :
    Ticket.old j ∈ D.tickets :=
  (D.at_iff _).mpr ⟨j,a,List.mem_append.mpr (Or.inl (by simp [lt]))⟩

theorem windows_iff (j : ℕ) (c : V) (t : Ticket V) :
    t ∈ D.windows j c ↔
      ∃ i : Table.Index (D.T.F j) c × ℕ, i.2 < ((D.A j).bank (D.T.F j) c).count ∧
        D.fits j c i ∧ Ticket.window j c i.1.val i.2 = t := by
  unfold windows
  dsimp only
  rw [List.mem_map]
  apply exists_congr
  rintro ⟨i,w⟩
  rw [List.mem_filter]
  change ((i,w) ∈ List.finRange _ ×ˢ List.range _ ∧ _) ∧ _ ↔ _
  rw [List.mem_product]
  simp only [List.mem_finRange,true_and,List.mem_range,decide_eq_true_eq,and_assoc]

theorem fresh_mem {P : Plan V} (h : (Blueprint.blank D).Valid P)
    {j : ℕ} (a : D.T.active j) {c : V} (hc : c ∈ (D.T.F j).anchors)
    (reg : ((D.T.F j).localSet c).card ≤ (D.A j).s)
    (i : Table.Index (D.T.F j) c × ℕ) (hi : i.2 < ((D.A j).bank (D.T.F j) c).count)
    (size : D.fits j c i) : Ticket.window j c i.1.val i.2 ∈ D.tickets := by
  have p := h.series.scene j a
  have mem : c ∈ (D.T.F j).order := (p.ord c).mpr (p.info hc).1
  apply (D.at_iff _).mpr
  refine ⟨j,a,?_⟩
  unfold ticketsAt
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,?_,?_⟩))
  · exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨mem,decide_eq_true ⟨hc,reg⟩⟩)
  · exact (D.windows_iff j c _).mpr ⟨i,hi,size,rfl⟩

end Page
end Polylog.Fund
