import Polylog.JointScaleRow

/-! Recover the full shared matrix from the stored point, ready for the next domain. No further optimizer call is required. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Fund.Packed (axes vector arrayWord Axis pairs)

noncomputable def projectAt (x : Word) :=
  let env := extractPrefix x
  let args := accum env
  let data := pack (items env) (context env) (pairBits (extractPrefix args,discardPrefix x))
  peak (walk contributionAt data (discardPrefix args))

noncomputable def projectAt_machine : PolyComputes projectAt :=
  let env := extractPrefix_computes
  let args := after env accum_computes
  let data := pack_computes (after env items_computes) (after env context_computes)
    ((first args).pair discardPrefix_computes)
  let m := after (walk_machine contributionAt_machine data (second args)) peak_machine
  m

noncomputable def project (all vals e ids : Word) :=
  walk projectAt (pack (axesWord all) vals (pairBits (e,ids))) (cross all all)

noncomputable def project_machine {f g h k : Word → Word} (all : PolyComputes f)
    (vals : PolyComputes g) (e : PolyComputes h) (ids : PolyComputes k) :
    PolyComputes (fun x => project (f x) (g x) (h x) (k x)) :=
  walk_machine projectAt_machine (pack_computes (after all axesWord_machine) vals (e.pair ids))
    (cross_machine all all)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (A : Form V (V × V)) (x : Axis V → ℚ)
    (order : List ↥A.I) (all : ∀ i, i ∈ order)
include hc all

theorem project_eq :
    project (setKey c Finset.univ) (arrayWord (Fund.Packed.vector (axes V) x).data)
      (BinaryRational.encode A.E) (listKey (duo c c) (order.map Subtype.val)) = metric (A.shared x) := by
  have p := vector_eq (pairs V) (fun a : V × V => A.shared x a.1 a.2)
  change _ = arrayWord (Fund.Packed.vector (pairs V) (fun a => A.shared x a.1 a.2)).data
  rw [p,RationalArray.encode,List.map_map,project,setKey,cross_eq]
  refine walk_eq (pairs V) (duo c c) (fun a => BinaryRational.encode (A.shared x a.1 a.2)) ?_
  rintro ⟨u,v⟩ _
  simp only [projectAt,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack]
  exact maximum_eq c hc A x u v order all

end Polylog.Exact.JointBits
