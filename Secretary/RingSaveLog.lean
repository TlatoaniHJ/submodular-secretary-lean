import Secretary.RingStoredLog

/-! The chronological record survives each call to the oracle program,
including rejections. Its second component records precisely the
strictly positive gains, even when the actual output is still empty. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable {M f} {m : Data n} {S out : Items n} {e : Fin n} {l : Calendar.Log n}

theorem Stores.save_old (hs : Stores (zeroed f) m S l)
    (h : Sound M f m S out) (he : e ∉ S) (t : ℝ) (b : Fin n → ℝ) (y : Bool) :
    atPurchase (zeroed f) (rowCorrect (zeroed f)
      (General.save m out e t (reply f m S out e) b y).1 (insert e S)) (∅,∅) l := by
  apply atPurchase_imp _ hs.rows
  intro x s i hi hr
  rw [hs.buyers] at hi
  have hne : i ≠ e := fun h' => he (h' ▸ h.subset hi)
  have h₁ : (General.save m out e t (reply f m S out e) b y).1.rows i =
      updated m e (reply f m S out e) i := by cases y <;> simp [General.save,hne]
  have h₂ : (General.save m out e t (reply f m S out e) b y).1.scoreBase i =
      m.scoreBase i := by cases y <;> simp [General.save,hne]
  unfold rowCorrect
  rw [h₁,h₂]
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1.trans (Finset.subset_insert ..),
    update_scores M h e hi hr⟩

theorem Stores.saved (hs : Stores (zeroed f) m S l)
    (h : Sound M f m S out) (he : e ∉ S) (t : ℝ) (b : Fin n → ℝ) (y : Bool) :
    Stores (zeroed f) (General.save m out e t (reply f m S out e) b y).1
      (insert e S) (if y then l ++ [(t,e)] else l) := by
  have ho := hs.save_old h he t b y
  cases y
  · exact ⟨hs.state,ho⟩
  · simp only [ite_true]
    constructor
    · rw [show closeLog (zeroed f) (∅,∅) (l ++ [(t,e)]) =
        takeBuyer (zeroed f) (closeLog (zeroed f) (∅,∅) l) e by simp [closeLog],hs.state]
      have hq := reply_current h e (i:=e) (Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_self ..,fun hh => he (h.subset hh)⟩)
      simp [takeBuyer,General.save,h.value,hq]
    · rw [atPurchase_snoc,hs.state]
      refine ⟨ho,?_⟩
      simp only [rowCorrect,General.save,ite_true,Function.update_self]
      exact ⟨trivial,trivial,trivial,h.positive,h.subset.trans (Finset.subset_insert ..),
        fun _ hj => reply_current h e hj⟩

variable (M f)

/-- Extract the times and labels of purchases from a concrete execution. -/
def programLog (u : Draws n) (xs : List (Fin n)) : Calendar.Log n :=
  List.reverseRecOn (motive := fun _ => Calendar.Log n) xs [] fun ys i L =>
    let m : Data n := ((General.algorithm n).run M f u ys).memory
    let m' : Data n := ((General.algorithm n).run M f u (ys ++ [i])).memory
    if i ∈ m'.purchases then L ++ [(m.clocks.headD 1,i)] else L

theorem programLog_snoc (u : Draws n) (xs : List (Fin n)) (i : Fin n) :
    let m : Data n := ((General.algorithm n).run M f u xs).memory
    let m' : Data n := ((General.algorithm n).run M f u (xs ++ [i])).memory
    programLog M f u (xs ++ [i]) =
      if i ∈ m'.purchases then programLog M f u xs ++ [(m.clocks.headD 1,i)]
      else programLog M f u xs := by
  unfold programLog
  rw [List.reverseRecOn_concat]

theorem execution_stores (hn : Nonnegative f) (hf : Submodular f)
    (u : Draws n) (xs : List (Fin n)) (hx : xs.Nodup) :
    let s := (General.algorithm n).run M f u xs
    Stores (zeroed f) s.memory s.seen (programLog M f u xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp only [programLog,List.reverseRecOn_nil]
    exact stores_initial (zeroed f) u (f ∅)
  | append_singleton xs e ih =>
    obtain ⟨hx,_,hd⟩ := List.nodup_append.mp hx
    let s := (General.algorithm n).run M f u xs
    obtain ⟨hseen,h⟩ := execution_sound M f hn hf u xs hx
    have he : e ∉ s.seen := by
      rw [show s.seen = _ from hseen,List.mem_toFinset]
      exact fun h => hd e h e (by simp) rfl
    have hn' : e ∉ (show Data n from s.memory).purchases := fun h' => he (h.subset h')
    dsimp only
    rw [programLog_snoc,Rule.snoc (General.algorithm n) M f u xs e]
    let a := reply f s.memory s.seen s.accepted e
    let r := (((General.step s.memory (insert e s.seen) s.accepted e).next a).run
      M (insert e s.seen)).1
    let t := (show Data n from s.memory).clocks.headD 1
    let L := programLog M f u xs
    change Stores (zeroed f) r.1 (insert e s.seen) (if e ∈ r.1.purchases then L ++ [(t,e)] else L)
    obtain ⟨b,y,hy,_⟩ := h.step_save (e:=e) a
    rw [show r = _ from hy]
    have hstep := (ih hx).saved h he t b y
    have hy' : e ∈ (General.save s.memory s.accepted e t a b y).1.purchases ↔ y = true := by
      cases y <;> simp [General.save,hn']
    rw [if_congr hy' rfl rfl]
    exact hstep

theorem purchasedValue_log (hn : Nonnegative f) (hf : Submodular f)
    (π : Equiv.Perm (Fin n)) (u : Draws n) :
    purchasedValue M f π u = zeroed f (closeLog (zeroed f) (∅,∅)
      (programLog M f u ((List.finRange n).map π))).2 := by
  have h := execution_stores M f hn hf u _ ((List.nodup_finRange n).map π.injective)
  rw [h.state]
  rfl

theorem positiveExpected_log (hn : Nonnegative f) (hf : Submodular f) :
    positiveExpected M f = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), ∫ u, zeroed f (closeLog (zeroed f) (∅,∅)
        (programLog M f u ((List.finRange n).map π))).2 ∂draws n := by
  simp only [positiveExpected,purchasedValue_log M f hn hf]

end
end Secretary.General.Forecast.Rings
