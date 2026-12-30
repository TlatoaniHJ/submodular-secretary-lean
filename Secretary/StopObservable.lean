import Secretary.StopPathMeas

/-! Measurability of the normalized calendar rewards, jointly in
the observation time and the schedule. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)

variable {Ω : Type} [MeasurableSpace Ω] {v : Ω → List Stop} {t : Ω → ℝ}

theorem stop_time_meas {e : Ω → Stop} (he : Measurable e) :
    Measurable (fun ω => (e ω).time) := (stopCode_iff.mp he).fst

theorem stop_rank_meas {e : Ω → Stop} (he : Measurable e) :
    Measurable (fun ω => (e ω).rank) := (stopCode_iff.mp he).snd

theorem realCast_meas {g : Ω → ℕ} (hg : Measurable g) :
    Measurable (fun ω => (g ω : ℝ)) := (measurable_of_countable _).comp hg

theorem visible_meas {m : ℕ} {b : Ω → Fin m → ℝ} (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun ω => Calendar.visible (b ω) (t ω)) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [Calendar.mem_visible]
  exact measurableSet_setOfPred.mp (measurableSet_le hb.eval ht)

theorem remaining_meas {e : Ω → Stop} (he : Measurable e) {d : Ω → ℝ} (hd : Measurable d) :
    Measurable (fun ω => remaining (e ω) (d ω)) := by
  have hr := realCast_meas (stop_rank_meas he)
  exact ((measurable_const.sub (measurable_const.div hr)).mul hd).add
    ((measurable_const.sub (stop_time_meas he)).div hr)

theorem stepPair_meas (k : ℕ) {e : Ω → Stop} (he : Measurable e) {c : Ω → ℕ}
    (hc : Measurable c) {s : Ω → ℝ × ℝ} (hs : Measurable s) :
    Measurable (fun ω => stepPair k (e ω) (c ω) (s ω)) := by
  have hm := realCast_meas (hc.max (stop_rank_meas he))
  apply (remaining_meas he hs.fst).prodMk
  exact Measurable.ite (measurableSet_eq_fun hc measurable_const) hs.snd
    (((measurable_const.sub (measurable_const.div hm)).mul hs.snd).add
      ((hs.fst.mul ((realCast_meas hc).div_const _)).div hm))

theorem positions_fold (k : ℕ) (g : ℝ → ℕ) (l : List Stop) :
    positions k (plain k) g l = l.foldl (fun s e => stepPair k e (g e.time) s) (1,0) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [plain_snoc,ih,List.foldl_append]
    rfl

theorem positions_meas (k : ℕ) (hv : Measurable v) (ht : Measurable t)
    {m : ℕ} {b : Ω → Fin m → ℝ} (hb : Measurable b) :
    Measurable (fun ω => positions k (plain k) (counts (t ω) (b ω)) (v ω)) := by
  simp only [positions_fold]
  apply fold_meas hv measurable_const
  intro s e hs he
  apply stepPair_meas k he _ hs
  exact (measurable_of_countable Finset.card).comp
    (visible_meas hb ((stop_time_meas he).div ht))

theorem momentReward_meas (k m : ℕ) (hv : Measurable v) (ht : Measurable t) :
    Measurable (fun ω => (moments k (plain k) (v ω) (t ω) m).2) :=
  ((positions_meas k (hv.comp measurable_fst) (ht.comp measurable_fst)
    (m := m) measurable_snd).snd.stronglyMeasurable.integral_prod_right'
      (ν := Residual.birthLaw m)).measurable

theorem survivor_meas (hv : Measurable v) : Measurable (fun ω => survivor (v ω)) :=
  fold_meas hv measurable_const (fun _ d e => remaining e d)
    (fun _ _ hd he => remaining_meas he hd)

theorem sampleRow_meas (k : ℕ) (hv : Measurable v) (ht : Measurable t) (i : Slot k) :
    Measurable (fun ω => sampleRow k (v ω) (t ω) i) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_const (length_meas hv)) _
    measurable_const
  simp only [readColumn]
  split_ifs
  · exact measurable_const
  · exact survivor_meas hv
  · exact (momentReward_meas _ _ hv ht).const_mul _


end
end Secretary.RankStop
