import Secretary.SampleProfile
import Secretary.BudgetWitness

/-! A counted online sample rule. The seed is a subset whose size
determines the length of the rejected prefix. The second phase
examines at most k qualifying positive-singleton-gain arrivals. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

structure SampleState (n : ℕ) where
  left : ℕ
  sample : Items n
  scores : Fin n → ℝ
  count : ℕ
  base : ℝ
  current : ℝ

def passes (b : ℕ) (base : ℝ) (s : Fin n → ℝ) (S : Items n) (i : Fin n) : Prop :=
  base < s i ∧ i ∈ qualifies s b S

def sampleMove (m : SampleState n) (i : Fin n) (v y : ℝ) : SampleState n × Bool :=
  let s := Function.update m.scores i v
  if 0 < m.left then
    (⟨m.left-1,insert i m.sample,s,0,m.base,m.base⟩,false)
  else if passes b m.base s m.sample i then
    if m.count < k ∧ m.current < y then
      ({ m with count := m.count+1, current := y },true)
    else ({ m with count := m.count+1 },false)
  else (m,false)

def sampleTree (n : ℕ) : QueryPolicy (Items n) n where
  State := SampleState n
  initial U v := ⟨U.card,∅,fun _ => 0,0,v,v⟩
  step m _ A i := .ask {i} fun v => .ask (insert i A) fun y => .pure (sampleMove b k m i v y)

def sampleMachine (m : SampleState n) (j : ℕ) (S A : Items n) :
    ExecutionState (sampleTree b k n).compile := ⟨(m,2*j+1),S,A⟩

theorem sample_advance (m : SampleState n) (j : ℕ) (S A : Items n) (ha : A ⊆ S) (i : Fin n) :
    SubmodularSecretary.advance (sampleTree b k n).compile k f (sampleMachine b k m j S A) i =
      let r := sampleMove b k m i (f {i}) (f (insert i A))
      sampleMachine b k r.1 (j+1) (insert i S)
        (if r.2 = true ∧ A.card < k then insert i A else A) := by
  have h1 : ({i} : Items n) ⊆ insert i S := singleton_subset_iff.mpr (mem_insert_self _ _)
  have h2 : insert i A ⊆ insert i S := insert_subset_insert _ ha
  simp only [SubmodularSecretary.advance,sampleMachine,QueryPolicy.compile,sampleTree,
    QueryTree.eval,SubmodularSecretary.Observation.value,inter_eq_left.mpr h1,inter_eq_left.mpr h2,
    show 2*j+1+(0+1+1) = 2*(j+1)+1 by omega]

theorem sample_prefix (U : Items n) (l : List (Fin n)) (h : l.length ≤ U.card) :
    ∃ g : Fin n → ℝ, (∀ i ∈ l.toFinset, g i = f {i}) ∧
      runList (sampleTree b k n).compile k f U l =
        sampleMachine b k ⟨U.card-l.length,l.toFinset,g,0,f ∅,f ∅⟩ l.length l.toFinset ∅ := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0,by simp,rfl⟩
  | append_singleton l i ih =>
    simp only [List.length_append,List.length_singleton] at h
    obtain ⟨g,hg,he⟩ := ih (by omega)
    refine ⟨Function.update g i (f {i}),?_,?_⟩
    · intro j hj
      by_cases hji : j = i
      · simp [hji]
      simp only [Function.update_of_ne hji]
      exact hg j (by simpa [hji] using hj)
    · have hi : (l ++ [i]).toFinset = insert i l.toFinset := by ext; simp
      unfold runList at he ⊢
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,he,sample_advance _ _ _ _ _ _ _
        (empty_subset _)]
      simp only [sampleMove,show 0 < U.card-l.length by omega,ite_true,
        Bool.false_eq_true,false_and,ite_false,List.length_append,List.length_singleton,hi,Nat.sub_sub]


end
end Secretary.RankStop
