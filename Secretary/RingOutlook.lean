import Secretary.RingOrderedLoss

/-! Deleting a clock point at or before s leaves all future options
unchanged. Thus the conditional visibility bound can use the clocks
after s, as well as the other labels' birth times. -/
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

variable {s t : ℝ} {z : Seeds n} {a : Slot n}

theorem quiet_slots (i : Fin n) :
    z i ∈ quiet s t ↔ ∀ b : Slot n, validSlot z b → b.1 = i →
      time z b ∉ active (z i).1 s t := by
  constructor
  · rintro h ⟨j,k⟩ hk rfl
    exact h k hk
  exact fun h j hj => h (i,j) hj rfl

theorem quiet_remove (ha : validSlot z a) (hs : time z a ≤ s) (i : Fin n) :
    remove a.1 a.2 z i ∈ quiet s t ↔ z i ∈ quiet s t := by
  rw [quiet_slots,quiet_slots,remove_birth]
  constructor
  · intro h b hb hi he
    have hn : b ≠ a := by
      rintro rfl
      exact hs.not_gt he.2.1
    obtain ⟨c,rfl⟩ := lift_preimage hn
    have hc := (lift_valid ha).mpr hb
    apply h c hc hi
    rwa [lift_time hc]
  intro h b hb hi
  rw [lift_time hb]
  exact h (liftSlot a b) ((lift_valid ha).mp hb) hi

theorem options_remove (O : Items n) (t : ℝ) (ha : validSlot z a) (hs : time z a ≤ s) :
    options O s t (remove a.1 a.2 z) = options O s t z := by
  ext i
  simp only [options,Finset.mem_union,Finset.mem_filter,quiet_remove ha hs]

variable (O : Items n) (w : Items n → Items n → State n → ℝ)

def outlook (s t : ℝ) (z : Seeds n) := w (shown z s) (options O s t z)

theorem outlook_meas (s t : ℝ) (q : State n) :
    Measurable (fun z => outlook O w s t z q) :=
  (measurable_of_countable (fun p : Items n × Items n => w p.1 p.2 q)).comp
    ((shown_meas (t:=fun _ => s) measurable_const).prodMk (options_meas O s t))

theorem outlook_int {a : Seeds n → Seeds n} {b : Seeds n → State n}
    (ha : Measurable a) (hb : Measurable b) (s t : ℝ) :
    Integrable (fun z => outlook O w s t (a z) (b z)) (joint n) :=
  finite_int (a:=fun z => (shown (a z) s,options O s t (a z),b z))
    (fun p : Items n × Items n × State n => w p.1 p.2.1 p.2.2)
    (((shown_meas (t:=fun _ => s) measurable_const).comp ha).prodMk
      (((options_meas O s t).comp ha).prodMk hb))

variable {w O} {x : Fin n}

theorem outlook_shadow (hx : x ∈ O) (hn : ∀ S U q, 0 ≤ w S U q) (s t : ℝ) :
    (∫ z, outlook O w s t (hide x z) (shadow M f x (record s z)) ∂joint n) =
      ∫ z, outlook O w s t (hide x z) (replay M f s (hide x z)) ∂joint n := by
  refine (adaptive_integral_through (reassign_adaptive M f x) s
    (g:=fun z l => outlook O w s t (hide x z) (runList M f (omitLabel x l)))
    (fun _ => (outlook_meas O w s t _).comp (hide_meas x)) ?_ (fun _ _ => hn _ _ _)).trans ?_
  · intro z a ha hs
    have he : shown (remove a.1 a.2 z) s = shown z s := by
      ext i
      rw [shown_mem,shown_mem,remove_birth]
    simp only [outlook,shown_hide,he]
    unfold hide
    simp only [options_update O hx,options_remove O t ha hs]
  exact integral_congr_ae (fresh.mono fun z hz =>
    congrArg (outlook O w s t (hide x z)) (replay_omit M f hz s x))

/-- An eligible charge vanishes on previously purchased labels, and
cannot fall when the unpurchased owner is hidden from the nominees. -/
structure EligibleTest (x : Fin n) (w : Items n → Items n → State n → ℝ) : Prop where
  nonneg : ∀ S U q, 0 ≤ w S U q
  spent : ∀ S U l, x ∈ (runList M f l).1 → w S U (runList M f l) = 0
  erase : ∀ S U q, Valid M q → q.1 ⊆ S → x ∉ q.1 → w S U q ≤ w (S.erase x) U q

theorem outlook_bound (hx : x ∈ O) (hw : EligibleTest M f x w) (s t : ℝ) :
    (∫ z, outlook O w s t z (replay M f s z) ∂joint n) ≤
      ∫ z, outlook O w s t (hide x z) (replay M f s (hide x z)) ∂joint n := by
  rw [← outlook_shadow M f hx hw.nonneg]
  refine integral_mono_ae (outlook_int O w (a:=id) measurable_id (replay_meas M f s) s t)
    (outlook_int O w (hide_meas x)
      ((measurable_of_countable (shadow M f x)).comp (record_meas s)) s t) ?_
  filter_upwards [fresh] with z hz
  change outlook O w s t z (replay M f s z) ≤ outlook O w s t (hide x z) _
  by_cases he : x ∈ (runList M f (record s z)).1
  · rw [← replay_record M f hz,outlook,hw.spent _ _ _ he]
    exact hw.nonneg _ _ _
  have hg : Growing (record s z) := growing_marks z _ (plan_order s z)
  rw [sync M f hg x he,replay_record M f hz]
  rw [replay_record M f hz] at he
  have h := replay_valid M f s z
  rw [outlook,outlook,shown_hide,hide,options_update O hx]
  exact hw.erase _ _ _ h.1 h.2 he

/-- The visibility bound for a test of the state, the current visible
set and the future options. The test horizon y can differ from the
terminal time t used in forming the options. -/
theorem outlook_posterior (hx : x ∈ O) (hw : EligibleTest M f x w) {y : ℝ}
    (hsy : s ≤ y) (hy : start ≤ y) (t : ℝ) :
    (∫ z, included x (fun a => outlook O w s t a (replay M f s a)) y z ∂joint n) ≤
      horizon y * ∫ z, outlook O w s t z (replay M f s z) ∂joint n := by
  let g := fun z => outlook O w s t z (replay M f s z)
  have hi : Integrable g (joint n) :=
    outlook_int O w (a:=id) measurable_id (replay_meas M f s) s t
  have he := separate x (born_meas (horizon y)).compl (g:=fun z => g (hide x z))
    (fun z r => by simp [hide])
  rw [measureReal_compl (born_meas _),probReal_univ,born_probability (hor_mem hy)] at he
  have hh (z : Seeds n) :
      (born (horizon y))ᶜ.indicator (fun _ => (1:ℝ)) (z x) * g (hide x z) =
        g z - included x g y z := by
    by_cases h : x ∈ shown z y
    · have hm : z x ∉ (born (horizon y))ᶜ := fun h' => h' (shown_mem.mp h)
      simp only [included,h,↓reduceIte,Set.indicator_of_notMem hm,zero_mul,sub_self]
    have hm : z x ∈ (born (horizon y))ᶜ := fun h' => h (shown_mem.mpr h')
    have hs : x ∉ shown z s := fun h' => h (shown_mono z hsy h')
    have hu : g (hide x z) = g z := by
      dsimp only [g,outlook]
      rw [replay_hide M f (i:=x) (lt_of_not_ge (mt shown_mem.mpr hs)),shown_hide,
        Finset.erase_eq_of_notMem hs,hide,options_update O hx]
    simp only [included,h,↓reduceIte,Set.indicator_of_mem hm,one_mul,sub_zero,hu]
  simp_rw [hh] at he
  rw [integral_sub hi (included_int x hi y)] at he
  have hh' : (∫ z, g z ∂joint n) ≤ ∫ z, g (hide x z) ∂joint n :=
    outlook_bound M f hx hw s t
  change (∫ z, included x g y z ∂joint n) ≤ horizon y * ∫ z, g z ∂joint n
  linarith only [he,mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr (hor_mem hy).2)]


end
end Secretary.General.Forecast.Rings
