import Secretary.StopOrders

/-! The counted policy has exactly the continuation value after
averaging over the private seeds and the actual permutation law. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


theorem playMean_sum (m : ℕ) (hm : Sᶜ.card = m) :
    ∑ l ∈ orders Sᶜ, playMean p f S r l = (m.factorial:ℝ) * future p f S r := by
  induction m generalizing S r with
  | zero =>
    have he := card_eq_zero.mp hm
    have hs : S = univ := by simpa using congrArg (fun T : Items n => Tᶜ) he
    subst S
    have ho : orders (∅ : Items n) = {[]} := by
      ext l; cases l <;> simp [mem_orders]
    simp [ho,playMean,playValue,play,future_terminal]
  | succ m ih =>
    have hc : Sᶜ.Nonempty := card_pos.mp (by omega)
    rw [orders_split hc]
    have hi (i : Fin n) (hh : i ∈ Sᶜ) :
        ∑ l ∈ orders (Sᶜ.erase i), playMean p f S r (i :: l) =
          (m.factorial:ℝ) * afterArrival p f S r i (future p f) := by
      have hl : (insert i S)ᶜ.card = m := by
        rw [compl_insert,card_erase_of_mem hh,hm,Nat.succ_sub_one]
      rw [← compl_insert]
      have he (l) (h : l ∈ orders (insert i S)ᶜ) : i ∉ l := by
        have hu := ((mem_orders _ _).mp h).2
        rw [← List.mem_toFinset,hu]
        simp
      trans ∑ l ∈ orders (insert i S)ᶜ, (playMean p f (insert i S) r l +
        acceptProb p f S r i * (playMean p f (insert i S) (i :: r) l -
          playMean p f (insert i S) r l))
      · exact sum_congr rfl fun l h => playMean_cons p f S r i l (he l h)
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,ih _ _ hl,ih _ _ hl,afterArrival]
      ring
    rw [sum_congr rfl hi,← mul_sum,future_step p f S r hc,hm,Nat.factorial_succ,
      Nat.cast_mul]
    have hp : (0:ℝ) < ↑(m+1:ℕ) := by positivity
    field_simp

theorem tree_expected :
    expectedValue (birthLaw n) (treePolicy p n).compile k f = future p f ∅ [] := by
  unfold expectedValue
  simp only [fun z π => (machine_perm p f z π).1]
  change _ * (∑ π : Equiv.Perm (Fin n),
    playMean p f ∅ [] ((List.finRange n).map π)) = _
  have he := playMean_sum p f ∅ [] n (by simp)
  rw [compl_empty] at he
  rw [orders_perms (playMean p f ∅ []),he,Fintype.card_perm,Fintype.card_fin,
    inv_mul_cancel_left₀ (by positivity)]

theorem tree_calendar (hk : 0 < k) (hf : Submodular f) :
    expectedValue (birthLaw n) (treePolicy p n).compile k f =
      ∫ w, scheduleValue f (pathAt p 1 w) ∂pathLaw p :=
  (tree_expected p f).trans (future_calendar p f hk hf).symm

end
end Secretary.RankStop
