import Secretary.MatroidModel

/-! Independent Bernoulli selection along a list of distinct labels.
The chord inequality follows by exposing a single coin and comparing
its marginal gain at the two endpoint probabilities. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

def mix (p a b : ℝ) := (1-p)*a + p*b

theorem mix_le {p a b c d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : a ≤ c) (h' : b ≤ d) : mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left h' hp.1)

def select : List (Fin n) → ℝ → Objective n → Objective n
  | [], _, F => F
  | i::L, p, F => fun A => mix p (select L p F A) (select L p F (insert i A))

variable {L : List (Fin n)} {p q r : ℝ}

theorem select_submodular (hs : Submodular f) (L : List (Fin n)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Submodular (select L p f) := by
  induction L with
  | nil => exact hs
  | cons i L ih =>
    intro A B
    have h := mix_le hp (ih A B) (ih (insert i A) (insert i B))
    rw [show insert i A ∪ insert i B = insert i (A ∪ B) by ext; simp,
      show insert i A ∩ insert i B = insert i (A ∩ B) by ext; simp; tauto] at h
    simp only [select,mix] at *
    linarith only [h]

theorem select_delta (hs : Submodular f) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hle : p ≤ q) (hi : i ∉ L) (A : Items n) :
    select L q f (insert i A) - select L q f A ≤ select L p f (insert i A) - select L p f A := by
  induction L generalizing A with
  | nil => exact le_rfl
  | cons j L ih =>
    have hij : i ≠ j := by simp at hi; exact hi.1
    have hi' : i ∉ L := by simp at hi; exact hi.2
    by_cases ha : i ∈ A
    · simp [ha]
    have hh := select_submodular hs L hp (insert i A) (insert j A)
    have e : insert i A ∩ insert j A = A := by ext; simp; grind
    rw [insert_union,union_eq_right.mpr (subset_insert _ _),e] at hh
    have h := mix_le hq (ih hi' A) (ih hi' (insert j A))
    simp only [select,Finset.insert_comm j i,mix] at h ⊢
    linarith only [h,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hh)]

def Chords (g : ℝ → ℝ) : Prop :=
  ∀ {p q r : ℝ}, p ∈ Set.Icc (0:ℝ) 1 → q ∈ Set.Icc (0:ℝ) 1 →
    r ∈ Set.Icc (0:ℝ) 1 → p ≤ q → mix r (g p) (g q) ≤ g (mix r p q)

theorem mix_mem (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : mix r p q ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · simpa [mix] using mix_le hr hp.1 hq.1
  · simpa [mix] using mix_le hr hp.2 hq.2

theorem select_chords (hs : Submodular f) (hl : L.Nodup) (A : Items n) :
    Chords (fun p => select L p f A) := by
  induction L generalizing A with
  | nil =>
    intro p q r _ _ _ _
    simp only [select,mix]
    exact le_of_eq (by ring)
  | cons i L ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    intro p q r hp hq hr hle
    have h := mix_le (mix_mem hp hq hr) (ih hl' A hp hq hr hle) (ih hl' (insert i A) hp hq hr hle)
    apply le_trans _ h
    have hd := select_delta hs hp hq hle hi A
    simp only [select,mix]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
      (sub_nonneg.mpr hle)) (sub_nonneg.mpr hd)]

theorem select_mono {g : Objective n} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ B, A ⊆ B → B ⊆ A ∪ L.toFinset → f B ≤ g B) :
    select L p f A ≤ select L p g A := by
  induction L generalizing A with
  | nil => exact h A Subset.rfl subset_union_left
  | cons i L ih =>
    apply mix_le hp
    · apply ih
      intro B ha hb
      exact h _ ha (hb.trans (by simp))
    · apply ih
      intro B ha hb
      exact h _ ((subset_insert _ _).trans ha) (hb.trans (by simp))

theorem select_const (L : List (Fin n)) (p c : ℝ) (A : Items n) :
    select L p (fun _ => c) A = c := by
  induction L generalizing A with
  | nil => rfl
  | cons i L ih => simp only [select,ih,mix]; ring

theorem select_zero (L : List (Fin n)) (A : Items n) :
    select L 0 f A = f A := by
  induction L generalizing A with
  | nil => rfl
  | cons i L ih => simp [select,mix,ih]

theorem select_additive (hl : L.Nodup) (ha : Disjoint A L.toFinset) (d : Fin n → ℝ) (p : ℝ) :
    select L p (fun X => ∑ i ∈ X, d i) A =
      (∑ i ∈ A, d i) + p * (∑ i ∈ L.toFinset, d i) := by
  induction L generalizing A with
  | nil => simp [select]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,disjoint_insert_right] at ha
    have h : i ∉ L.toFinset := by simpa using hi
    have hd : Disjoint (insert i A) L.toFinset := disjoint_insert_left.mpr ⟨h,ha.2⟩
    simp only [select]
    rw [ih hl ha.2,ih hl hd,List.toFinset_cons,sum_insert h,sum_insert ha.1]
    unfold mix
    ring

theorem select_pointwise {F : ℝ → Objective n} (hF : ∀ B, Chords (fun x => F x B))
    (L : List (Fin n)) (A : Items n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Chords (fun x => select L p (F x) A) := by
  induction L generalizing A with
  | nil => exact hF A
  | cons i L ih =>
    intro a b r ha hb hr hab
    apply le_trans _ (mix_le hp (ih A ha hb hr hab) (ih (insert i A) ha hb hr hab))
    simp only [select,mix]
    exact le_of_eq (by ring)

end
end Secretary.General.Forecast
