import Polylog.ChoiceWord

namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Fund.Packed

/-- Each toggle position can contribute a signed discount. The last
row pays the new price, leaving every preceding coefficient unchanged. -/
structure Layout where
  header : Word
  rows : List Choice
  cap : ℕ
  price : Word
  amounts : List (ℕ × ℕ)

namespace Layout
def debit (a : ℕ × ℕ) : Choice := ⟨a.1,rational (-(a.2:ℚ)),rational 0⟩
def delta (bs : List Bool) (a : ℕ × ℕ) : ℚ :=
  if enabled bs a.1 then -(a.2:ℚ) else 0

def due (p : Layout) (bs : List Bool) := (p.cap:ℚ)+(p.amounts.map (delta bs)).sum
def query (p : Layout) (bs : List Bool) :=
  p.header ++ WordList.encode (p.rows.map (chosen bs)) ++
    WordList.cons (pairBits (p.price,rational (p.due bs))) []

def encode (p : Layout) := WordList.Fold.pack p.header (cells p.rows)
  (WordList.Fold.pack (rational p.cap) p.price (cells (p.amounts.map debit)))

def askInput (p : Layout) (bs : List Bool) := pairBits (p.encode,code bs)

theorem debits (p : Layout) (bs : List Bool) :
    pick (pairBits (code bs,cells (p.amounts.map debit))) =
      Numeric.scalars (p.amounts.map (delta bs)) := by
  rw [pick_eq,Numeric.scalars,List.map_map,List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply,debit,chosen,delta]
  by_cases e : enabled bs a.1 = true <;> simp [e]

end Layout
end Polylog.Exact.Votes
