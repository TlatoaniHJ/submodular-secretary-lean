import Secretary.PoolArithmetic
import FineArithmetic

/-! Integer coefficients of the threshold component. The score at a
profile is rounded down separately at each of the 72 possible pool
sizes used in the bound. Larger pools are charged zero. -/
namespace Secretary.RankStop

def mixQ : Nat := 10000000000000

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n-j) * falling n j

def poolCoeff (k b t N g : Nat) : Nat × Nat :=
  let m := N-g
  let j := min k (N-b)
  let pay := poolNumerator g m j
  let num := fastChoose N b * t^(b+1) * (100-t)^(N-b) * mixQ
  let den := 100^(b+1+(N-b)) * poolScale m * falling N j
  (pay.core*num/den, pay.outside*num/den)

def poolTable (k b t : Nat) : Vector (Vector (Nat × Nat) (k+1)) 72 :=
  Vector.ofFn fun i => Vector.ofFn fun g => poolCoeff k b t i.val g.val

def poolEntry {k : Nat} (row : Vector (Nat × Nat) (k+1)) (N u a v : Nat) (g : Fin (k+1)) :=
  let m := N-g.val
  if g.val ≤ N ∧ ((g.val ≤ a ∧ (m ≤ v ∨ v = 24)) ∨ (a ≤ g.val ∧ v ≤ m)) then
    let xy := row.get g
    (xy.1 * min u (g.val+u-a) + xy.2 * min v m) / u
  else mixQ

def poolFloor {k : Nat} (row : Vector (Nat × Nat) (k+1)) (N u a v : Nat) :=
  ((List.finRange (k+1)).map (poolEntry row N u a v)).foldr min mixQ

structure Scores where
  atProfile : Nat → Nat → Nat → Nat

def sampleScores (k b t : Nat) : Scores :=
  let w := poolTable k b t
  ⟨fun u a v => ((List.finRange 72).map fun i => poolFloor (w.get i) i.val u a v).sum⟩

end Secretary.RankStop
