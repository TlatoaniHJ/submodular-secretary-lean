import Secretary.Insertion
import Secretary.Cache

/-! Compare the finite historical tests with chronological compatibility.
All comparisons account for the intersections with the arrived set that
the oracle interpreter performs. -/
open Finset SubmodularSecretary
namespace Secretary.Arrival
open Payments Calendar
noncomputable section
variable {n : ℕ} {S T A : Items n} {v u : Fin n → ℝ} (M : Constraint n)

theorem ordered_ext (h : ∀ x ∈ S, u x = v x) : ordered S u = ordered S v := by
  apply List.Perm.eq_of_pairwise (le := before u)
    (fun _ _ _ _ => before_antisymm) (ordered_pairwise S u)
  · apply (ordered_pairwise S v).imp_of_mem
    intro x y hx hy hxy
    rwa [before,h _ ((ordered_mem _ _ _).mp hx),h _ ((ordered_mem _ _ _).mp hy)]
  · exact (List.mergeSort_perm S.toList _).trans (List.mergeSort_perm S.toList _).symm

theorem scan_univ (l : List (Fin n)) (G : Items n)
    (ha : A ∪ G ⊆ S) (hl : ∀ i ∈ l, i ∈ S) :
    (scan A l G).run M S = (scan A l G).run M univ := by
  induction l generalizing G with
  | nil => rfl
  | cons x xs ih =>
    have hx := insert_subset (hl x (by simp)) ha
    simp only [scan,Test.run,inter_eq_left.mpr hx,inter_univ]
    rw [ih _ _ (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
    split
    · rwa [union_insert]
    · exact ha

theorem nominees_ext (hs : A ⊆ S) (ht : T ⊆ S) (hv : ∀ x ∈ T \ A, u x = v x) :
    (nominees A T u).run M S = (nominees A T v).run M univ := by
  unfold nominees
  rw [ordered_ext hv]
  exact scan_univ M _ _ (by simpa using hs) (fun x hx =>
    ht (mem_sdiff.mp ((ordered_mem _ _ _).mp hx)).1)

theorem rows_iff (r : Fin n → Row n) (S : Items n) (b : Fin n → ℝ) (l : List (Fin n)) :
    ((checkRows r S b l).run M S).1 = true ↔
      ∀ i ∈ l, i ∈ ((nominees (r i).base (S.filter (fun x => b x ≤ (r i).time))
        (r i).scores).run M S).1 := by
  induction l with
  | nil => simp [checkRows,Test.run]
  | cons i l ih =>
    simp only [checkRows,Test.run_bind,List.forall_mem_cons]
    split
    next h => simp [h,ih]
    next h => simp [h,Test.run]

/-- Row metadata specify the actual prefix at every historical purchase.
The scores are handled separately by the proved cache invariant. -/
def Describes (r : Fin n → Row n) : Items n → Calendar.Log n → Prop
  | _, [] => True
  | A, (t,x)::xs =>
    (r x).time = t ∧ (r x).base = A ∧ Describes r (insert x A) xs

variable {r : Fin n → Row n} {l : Calendar.Log n} {f : Objective n}

theorem replay (b τ : Fin n → ℝ) (h : Describes r A l)
    (hb : ∀ x ∈ S, b x = τ x) (hv : ∀ p ∈ l, visible τ p.1 ⊆ S)
    (hs : ∀ i ∈ bought l, (r i).base ⊆ S ∧
      ∀ x ∈ S \ (r i).base, (r i).scores x = f (insert x (r i).base)) :
    (∀ i ∈ bought l, i ∈ ((nominees (r i).base (S.filter (fun x => b x ≤ (r i).time))
        (r i).scores).run M S).1) ↔ compatible M f τ A l := by
  induction l generalizing A with
  | nil => simp [bought,compatible]
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    obtain ⟨ht,ha,hrest⟩ := h
    have hi : i ∈ bought ((t,i)::l) := by simp [bought]
    have sub : bought l ⊆ bought ((t,i)::l) := by simp [bought]
    have hvis : visible τ t ⊆ S := hv (t,i) (by simp)
    have eq : S.filter (fun x => b x ≤ (r i).time) = visible τ t := by
      ext x
      rw [mem_filter,ht]
      constructor
      · rintro ⟨hx,hy⟩
        rwa [mem_visible,← hb x hx]
      · intro hx
        exact ⟨hvis hx,by rwa [hb x (hvis hx),← mem_visible]⟩
    have heq := nominees_ext M (hs i hi).1 hvis
      (v := fun x => f (insert x (r i).base))
      (u := (r i).scores)
      (fun x hx => (hs i hi).2 x (sdiff_subset_sdiff hvis Subset.rfl hx))
    have hrec := ih hrest (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      (fun i hi => hs i (sub hi))
    rw [show bought ((t,i)::l) = insert i (bought l) by simp [bought],
      forall_mem_insert,compatible,eq,heq,ha,hrec]

theorem check_compatible {m : Memory n} {e : Fin n} (b τ : Fin n → ℝ) (ha : A ⊆ S)
    (hc : Accurate f S A m) (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (hb : ∀ x ∈ insert e S, b x = τ x) (hv : ∀ p ∈ l, visible τ p.1 ⊆ insert e S) :
    ((checkRows (extend m e (answers f m (insert e S) A e)) (insert e S)
      b A.toList).run M (insert e S)).1 = true ↔ compatible M f τ ∅ l := by
  let r := extend m e (answers f m (insert e S) A e)
  have hr : Describes r ∅ l := by
    suffices ∀ D, Describes m.rows D l → Describes r D l from this _ hd
    clear hl hd hv
    induction l with
    | nil => exact fun _ _ => trivial
    | cons p l ih =>
      obtain ⟨t,x⟩ := p
      intro D h
      exact ⟨h.1,h.2.1,ih _ h.2.2⟩
  rw [rows_iff,← replay M b τ hr hb hv,hl]
  · simp [r]
  · intro i hi
    obtain ⟨h,_,h'⟩ := historical f (e := e) ha hc (hl ▸ hi)
    exact ⟨(h.trans ha).trans (subset_insert _ _),h'⟩

theorem Describes.ext {q : Fin n → Row n} (h : Describes r A l)
    (hs : ∀ i ∈ bought l, (q i).time = (r i).time ∧ (q i).base = (r i).base) :
    Describes q A l := by
  induction l generalizing A with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    obtain ⟨ht,hb⟩ := hs i (by simp [bought])
    have sub : bought l ⊆ bought ((t,i)::l) := by simp [bought]
    exact ⟨ht.trans h.1,hb.trans h.2.1,ih h.2.2 (fun i hi => hs _ (sub hi))⟩

theorem Describes.snoc {t : ℝ} {e : Fin n} (h : Describes r A l)
    (ht : (r e).time = t) (hb : (r e).base = A ∪ bought l) :
    Describes r A (l ++ [(t,e)]) := by
  induction l generalizing A with
  | nil => exact ⟨ht,by simpa [bought] using hb,trivial⟩
  | cons p l ih =>
    obtain ⟨w,i⟩ := p
    exact ⟨h.1,h.2.1,ih h.2.2 (by simpa [bought,union_insert,insert_union] using hb)⟩

def HasLog (m : Memory n) (A : Items n) :=
  ∃ l : Calendar.Log n, bought l = A ∧ Describes m.rows ∅ l

theorem HasLog.recorded {m : Memory n} {e : Fin n} (h : HasLog m A) (he : e ∉ A)
    (t : ℝ) (ans b : Fin n → ℝ) (y guard : Bool) :
    HasLog (record m A e t ans b y).1 (if y && guard then insert e A else A) := by
  obtain ⟨l,hl,hd⟩ := h
  have old : Describes (record m A e t ans b y).1.rows ∅ l := by
    apply hd.ext
    intro i hi
    have hne : i ≠ e := fun h => he (h ▸ show i ∈ A from hl ▸ hi)
    cases y <;> simp [record,extend,hne]
  split
  next hy =>
    have hy' := (Bool.and_eq_true _ _).mp hy |>.1
    refine ⟨l ++ [(t,e)],?_,old.snoc ?_ ?_⟩
    · rw [← hl]; simp [bought]
    · simp [record,hy']
    · simp [record,hy',hl]
  · exact ⟨l,hl,old⟩

/-- Every run on distinct labels has the metadata required by replay. -/
theorem stored_log (f : Objective n) (u : (algorithm n).Seed) (xs : List (Fin n))
    (hx : xs.Nodup) :
    let s := (algorithm n).run M f u xs
    HasLog s.memory s.accepted := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],rfl,trivial⟩
  | append_singleton xs e ih =>
    obtain ⟨hx,_,hd⟩ := List.nodup_append.mp hx
    let s := (algorithm n).run M f u xs
    have he : e ∉ s.accepted := by
      intro ha
      have hs : e ∈ s.seen := ((algorithm n).invariant M f u xs).1 ha
      rw [show s.seen = xs.toFinset from (cache f M u xs hx).1,List.mem_toFinset] at hs
      exact hd e hs e (by simp) rfl
    dsimp only
    rw [Rule.snoc]
    let a := answers f s.memory (insert e s.seen) s.accepted e
    let out := (((step s.memory (insert e s.seen) s.accepted e).next a).run M (insert e s.seen)).1
    change HasLog out.1 (if out.2 && M.indep (insert e s.accepted ∩ insert e s.seen)
      then insert e s.accepted else s.accepted)
    obtain ⟨t,b,y,hy⟩ := step_record M (insert e s.seen) s.accepted e s.memory a
    rw [show out = _ from hy]
    exact (ih hx).recorded he t a b y _

end
end Secretary.Arrival
