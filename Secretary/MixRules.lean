import Secretary.MixGrid

/-! A lottery among three concrete policies. The factors in the
integer comparison are probabilities in millionths. -/
namespace Secretary.RankStop

inductive MixRule
  | calendar (grid : Changes)
  | sample (b t : Nat)

def ruleScores (k : Nat) : MixRule → Scores
  | .calendar grid => calendarScores (mixPlan k grid)
  | .sample b t => sampleScores k b (min 100 t)

abbrev Lottery := Fin 3 → MixRule × Nat

def lottery (x y z : MixRule × Nat) : Lottery :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

def mixPass (k : Nat) (L : Lottery) : Bool :=
  let x := ruleScores k (L 0).1
  let y := ruleScores k (L 1).1
  let z := ruleScores k (L 2).1
  (L 0).2 + (L 1).2 + (L 2).2 == 1000000 &&
    (List.finRange k).all fun a =>
    (List.finRange (a.val+1)).all fun u =>
    (List.finRange 25).all fun v =>
      decide (323370 * mixQ ≤
        (L 0).2 * x.atProfile (u.val+1) (a.val+1) v.val +
        (L 1).2 * y.atProfile (u.val+1) (a.val+1) v.val +
        (L 2).2 * z.atProfile (u.val+1) (a.val+1) v.val)

end Secretary.RankStop
