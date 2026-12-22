import Polylog.Discount

namespace Polylog.Exact.Faces
variable {I K : Type} [DecidableEq I] [DecidableEq K]

abbrev Offer (I K : Type) := ℕ ⊕ (I ⊕ K)

def offers (order : List (I ⊕ K)) (cap : ℕ) : List (Offer I K) :=
  (prices cap).map Sum.inl ++ order.map Sum.inr

def propose (s : Call I K) : Offer I K → Call I K
  | .inl w => (s.1,s.2-w)
  | .inr i => (insert i s.1,s.2)

def accept (ask : Queries I K) (s : Call I K) (a : Offer I K) :=
  if ask (propose s a).1 (propose s a).2 then propose s a else s

def scanOffers (order : List (I ⊕ K)) (ask : Queries I K) (cap : ℕ) :=
  if ask ∅ cap then some (((offers order cap).foldl (accept ask) (∅,cap)).1)
  else none

omit [DecidableEq I] [DecidableEq K] in
theorem offers_length (order : List (I ⊕ K)) (cap : ℕ) :
    (offers order cap).length = Nat.clog 2 (cap+1) + order.length := by
  rw [offers,List.length_append,List.length_map,List.length_map,prices,discounts_size]

theorem offer_prices (ask : Queries I K) (ws : List ℕ) (cap : ℕ) :
    (ws.map Sum.inl).foldl (accept ask) (∅,cap) =
      (∅,ws.foldl (lowerPrice (ask ∅)) cap) := by
  induction ws generalizing cap with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.foldl_cons,accept,propose,lowerPrice]
    by_cases ok : ask ∅ (cap-w) = true
    · simpa only [ok,ite_true] using ih (cap-w)
    · simpa only [ok,Bool.false_eq_true,ite_false] using ih cap

theorem offer_flags (ask : Queries I K) (order : List (I ⊕ K)) (s : Call I K) :
    (order.map Sum.inr).foldl (accept ask) s =
      (grow (fun t => ask t s.2) order s.1,s.2) := by
  induction order generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,accept,grow]
    simp only [propose]
    by_cases ok : ask (insert i s.1) s.2 = true
    · simpa only [ok,ite_true] using ih (insert i s.1,s.2)
    · simpa only [ok,Bool.false_eq_true,ite_false] using ih s

theorem scanOffers_eq (order : List (I ⊕ K)) (ask : Queries I K)
    (inc : Increasing ask) (cap : ℕ) : scanOffers order ask cap = select order ask cap := by
  by_cases ok : ask ∅ cap = true
  · rw [scanOffers,ite_eq_left ok,offers,List.foldl_append,offer_prices,
      prices_search ask inc cap ok,offer_flags,select,locate,(probe_iff _).mpr ok]
    rfl
  · simp [scanOffers,select,locate,probe,ok]

theorem accept_le (ask : Queries I K) (s : Call I K) (a : Offer I K) :
    (accept ask s a).2 ≤ s.2 := by
  unfold accept
  by_cases ok : ask (propose s a).1 (propose s a).2 = true
  · rw [ite_eq_left ok]
    cases a <;> simp [propose]
  · rw [ite_eq_right ok]

theorem fold_agree {ask ask' : Queries I K} {cap : ℕ}
    (agree : ∀ s j, j ≤ cap → ask s j = ask' s j)
    (l : List (Offer I K)) (s : Call I K) (le : s.2 ≤ cap) :
    l.foldl (accept ask) s = l.foldl (accept ask') s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have bound : (propose s a).2 ≤ cap := by
      cases a <;> simp only [propose] <;> omega
    have eq : accept ask s a = accept ask' s a := by
      unfold accept
      rw [agree _ _ bound]
    rw [List.foldl_cons,List.foldl_cons,ih _ ((accept_le ask s a).trans le),eq]

theorem scan_agree {ask ask' : Queries I K} {cap : ℕ}
    (agree : ∀ s j, j ≤ cap → ask s j = ask' s j) (order : List (I ⊕ K)) :
    scanOffers order ask cap = scanOffers order ask' cap := by
  rw [scanOffers,scanOffers,agree _ cap le_rfl,fold_agree agree _ _ le_rfl]

end Polylog.Exact.Faces
