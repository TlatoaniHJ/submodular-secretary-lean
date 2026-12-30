import Secretary.ShortPlan

/-! Integer comparisons for the five refined calendars. -/
namespace Secretary.RankStop

def shortBudget (i : Fin 5) := if i.val < 3 then i.val+3 else i.val+13

def shortSum (k : ℕ) (a : Fin k) (v : Fin 2) : ℕ :=
  let d : Detail k := ⟨a.val+1,a.val+1,v.val,Nat.succ_pos _,a.isLt⟩
  let p := shortPlan k
  detailTotal d 10000000000000 p.den p.first p.row (orderAt k)

theorem short_check : ∀ i : Fin 5, ∀ a : Fin (shortBudget i), ∀ v : Fin 2,
    3233700000000 ≤ shortSum (shortBudget i) a v := by
  native_decide

end Secretary.RankStop
