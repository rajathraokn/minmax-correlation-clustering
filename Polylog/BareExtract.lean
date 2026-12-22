import Polylog.Blueprint

/-! The rational matrix of charges is proof data. Only the two natural counters at each vertex affect scheduling. Preserve the order of the jobs and the first answer for duplicate indices. -/

namespace Polylog.Fund.Bare
open Anchor Windows Shared

section
variable {V I : Type}

abbrev Job (V : Type) := Ledger V → (V → ℕ) × Ledger V

def drop {α : Type} (out : α × State V) : α × Ledger V := (out.1,out.2.book)

def Same (f : Task V) (g : Job V) := ∀ s, drop (f s) = g s.book

variable [DecidableEq I]

def collect (g : I → Job V) : List I → Ledger V → (I → V → ℕ) × Ledger V
  | [], t => (fun _ _ => 0,t)
  | i::is, t =>
    let a := g i t
    let r := collect g is a.2
    (fun j => if j = i then a.1 else r.1 j,r.2)

theorem collect_eq {f : I → Task V} {g : I → Job V} (is : List I)
    (ok : ∀ i ∈ is, Same (f i) (g i)) (s : State V) :
    drop (batch f is s) = collect g is s.book := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have e := ok i List.mem_cons_self s
    have r := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (f i s).2
    simp only [collect,← e,drop]
    rw [← r]
    rfl
end

/-! Store each child answer once, newest first. A left fold overwrites newer answers with older ones. This implements the original lookup even for duplicate keys and avoids a final reversal. -/

section
variable {V I : Type}

abbrev Row (I V : Type) := I × (V → ℕ)
abbrev Buffer (I V : Type) := List (Row I V) × Ledger V

def push (g : I → Job V) (b : Buffer I V) (i : I) : Buffer I V :=
  let z := g i b.2
  ((i,z.1) :: b.1,z.2)

theorem buffer_length (g : I → Job V) (l : List I) (b : Buffer I V) :
    (l.foldl (push g) b).1.length = b.1.length + l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih]
    simp only [push,List.length_cons]
    omega

variable [DecidableEq I]

def write (f : I → V → ℕ) (r : Row I V) (j : I) := if j = r.1 then r.2 else f j

def fetch (b : Buffer I V) := (b.1.foldl write (fun _ _ => 0),b.2)

theorem fetch_fold (g : I → Job V) (l : List I) (b : Buffer I V) :
    fetch (l.foldl (push g) b) =
      let z := collect g l b.2
      (b.1.foldl write z.1,z.2) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih]
    simp only [collect,push,List.foldl_cons]
    rfl

theorem table_eq (g : I → Job V) (l : List I) (t : Ledger V) :
    fetch (l.foldl (push g) ([],t)) = collect g l t := by
  rw [fetch_fold]
  rfl
end

/-! Projection commutes with every round. A deposit still precedes all child computations. -/

section
variable {V I : Type}

theorem rounds_eq {a : Rounds.Step V (State V)} {b : Rounds.Step V (Ledger V)}
    (ok : ∀ Z s, drop (a Z s) = b Z s.book) (n : ℕ) (Z : Finset V) (s : State V) :
    drop (Rounds.run a n Z s) = Rounds.run b n Z s.book := by
  induction n generalizing Z s with
  | zero => rfl
  | succ n ih =>
    rw [Rounds.run,Rounds.run]
    by_cases empty : Z.card = 0
    · simp only [empty,↓reduceIte]
      rfl
    simp only [empty,↓reduceIte,← ok,drop]
    rw [← ih]
    rfl

variable [DecidableEq V] [DecidableEq I]

def turn (P : Plan V) (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (l : List I) (new : I × ℕ → Finset V → Job V) (t : Ledger V) :=
  let w := Q.scheduled W Z l t P.L P.R
  let z := collect (fun i => new i (Q.child W w Z i)) w (t.post (Q.pool Z) (Q.book W) w)
  (Q.side W w Z (fun i => rep order (Q.child W w Z i) (z.1 i)),z.2)

theorem turn_eq (P : Plan V) (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (l : List I)
    {f : I × ℕ → Finset V → Task V} {g : I × ℕ → Finset V → Job V}
    (ok : ∀ i X, Same (f i X) (g i X)) (s : State V) :
    drop (play P order Q W Z l f s) = turn P order Q W Z l g s.book := by
  let w := Q.scheduled W Z l s.book P.L P.R
  have eq := collect_eq (f := fun i => f i (Q.child W w Z i))
    (g := fun i => g i (Q.child W w Z i)) w (fun i _ => ok i _) (post Q W Z w s)
  dsimp only [post] at eq
  dsimp only [play,deal,turn,drop,post]
  rw [← eq]
  rfl
end

/-! Each vertex stores its first successful turn. The counter supplies the default if the loop ends first. The identity even covers vertices outside the initial set. -/

section
variable {V I : Type}

structure Colors (V : Type) where
  live : Finset V
  book : Ledger V
  count : ℕ
  seen : V → Option ℕ

variable (p : Rounds.Step V (Ledger V))

def paint (s : Colors V) : Colors V :=
  if s.live.card = 0 then s else
  let r := p s.live s.book
  ⟨Rounds.rest s.live r.1,r.2,s.count+1,
    fun v => s.seen v <|> if r.1 v then some s.count else none⟩

def output (s : Colors V) := (fun v => (s.seen v).getD s.count,s.book)

theorem paint_spec (n : ℕ) (s : Colors V) :
    output ((paint p)^[n] s) =
      let r := Rounds.run p n s.live s.book
      (fun v => (s.seen v).getD (s.count + r.1 v),r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Rounds.run]
    by_cases h : s.live.card = 0
    · simp only [paint,h,↓reduceIte]
      cases n <;> simp [Rounds.run,h]
    simp only [paint,h,↓reduceIte]
    refine Prod.ext ?_ rfl
    dsimp only
    funext v
    cases s.seen v <;> cases (p s.live s.book).1 v <;> simp
    omega

def fresh (X : Finset V) (t : Ledger V) : Colors V := ⟨X,t,0,fun _ => none⟩

theorem colors_eq (n : ℕ) (X : Finset V) (t : Ledger V) :
    output ((paint p)^[n] (fresh X t)) = Rounds.run p n X t := by
  rw [paint_spec]
  simp [fresh]
end

/-! The selector reads only the remaining set and the old answers. A blank page supplies its fixed domains. -/

section
variable {V I : Type}

variable [DecidableEq V] (P : Plan V) (D : Page V)

def pick (new : ℕ → V → V → ℕ → Finset V → Job V)
    (U : Finset V) (f : Slot → V → ℕ) : Rounds.Step V (Ledger V) := fun Z =>
  match D.T.select Z with
  | none => fun t => (fun _ => true,t)
  | some (j,x,c) =>
    let F := D.T.F j
    let A := D.A j
    let J := A.family F x c (rep D.T.order ((Blueprint.blank D).domain U j) (f j))
    turn P D.T.order (J.pivot F) ((A.bank F c).windows (A.values F c)) Z
      (List.finRange (opponents F c).length) (fun i => new j c ((opponents F c).get i.1) i.2)

variable (old : ℕ → Blueprint V) (fresh : ℕ → V → V → ℕ → Blueprint V)
    (new : ℕ → V → V → ℕ → Finset V → Job V)
    (h : ∀ j c v k X, Same ((fresh j c v k).task P X) (new j c v k X))

include h in
theorem pick_eq (U : Finset V) (f : Slot → V → ℕ) (Z : Finset V) (s : State V) :
    drop (((Blueprint.assemble P D old fresh).record P U).step f Z s) =
      pick P D new U f Z s.book := by
  simp only [Machine.record,Blueprint.assemble,pick]
  cases e : D.T.select Z with
  | none => rfl
  | some a =>
    rcases a with ⟨j,x,c⟩
    exact turn_eq _ _ _ _ _ _ (fun i X => h j c _ i.2 X) _
end

/-! Discard the invoice after the old tasks. No matrix of accumulated charges needs to be evaluated or stored. -/

section
variable {V I : Type}

variable [DecidableEq V] (P : Plan V) (D : Page V)

def node (prior : ℕ → Finset V → Job V)
    (new : ℕ → V → V → ℕ → Finset V → Job V) (U : Finset V) : Job V := fun t =>
  let M := Blueprint.blank D
  let z := collect (fun j => prior j (M.domain U j)) (M.oldList U) t
  Rounds.run (pick P D new U z.1) U.card U z.2

theorem node_eq (old : ℕ → Blueprint V) (fresh : ℕ → V → V → ℕ → Blueprint V)
    (prior : ℕ → Finset V → Job V) (new : ℕ → V → V → ℕ → Finset V → Job V)
    (ho : ∀ j X, Same ((old j).task P X) (prior j X))
    (hn : ∀ j c v k X, Same ((fresh j c v k).task P X) (new j c v k X))
    (U : Finset V) : Same (((Blueprint.assemble P D old fresh).record P U).run)
      (node P D prior new U) := by
  intro s
  let M := Blueprint.blank D
  let R := (Blueprint.assemble P D old fresh).record P U
  have eq := collect_eq (f := R.jobs) (g := fun j => prior j (M.domain U j))
    (M.oldList U) (fun j _ => ho j _) s
  let z := batch R.jobs R.old s
  unfold node
  dsimp only
  rw [← eq]
  exact rounds_eq (pick_eq P D old fresh new hn U z.1) U.card U (add z.2 R.charge)
end

/-! Erasing the proof ledger of rational charges preserves every label. No validity, coverage or disjointness assumptions are required for this identity. -/

section
variable {V I : Type}

variable [DecidableEq V] (P : Plan V)

def run : Blueprint V → Finset V → Job V
  | .leaf, _ => fun t => (fun _ => 0,t)
  | .branch D old new, U =>
    node P D (fun j => run (old j)) (fun j c v k => run (new j c v k)) U

theorem run_eq (a : Blueprint V) (U : Finset V) :
    Same (a.task P U) (run P a U) := by
  induction a generalizing U with
  | leaf => rw [run,Blueprint.task]; exact fun _ => rfl
  | branch D old fresh ho hn =>
    rw [run,Blueprint.task]
    exact node_eq P D old fresh _ _ ho hn U

theorem extract_eq (a : Blueprint V) :
    (run P a P.G.verts Ledger.start).1 = Blueprint.extract P a :=
  congrArg Prod.fst (run_eq P a P.G.verts initial).symm
end

end Polylog.Fund.Bare
