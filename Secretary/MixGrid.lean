import Secretary.MixPool
import Secretary.DetailCompare

/-! Fixed rank calendars. Cache two zero-outsider entries for each a,
and three positive-outsider entries at each of five interpolation
nodes. All entries are computed by the proved Taylor recurrence. -/
namespace Secretary.RankStop

abbrev Changes := Array (List (Nat × Nat))

def mixPlan (k : Nat) (grid : Changes) : Plan k where
  den := 1600
  first := 240
  pos := by decide
  lt := by decide
  row i j :=
    if j.val = k then 0 else
      min k (((grid[j.val]?).getD []).foldl (fun r v => if 4*v.1 ≤ i then v.2 else r) 0)
  bound i j := by split <;> simp
  done i := by simp

def mixTotal {k : Nat} (p : Plan k) (u a v : Nat) : Nat :=
  let d : Detail k := ⟨u+1,min k a,v,Nat.succ_pos _,Nat.min_le_left _ _⟩
  detailTotal d mixQ p.den p.first p.row (orderAt k)

def knot (i : Fin 5) := max 1 (6*i.val)

def leftNode (v : Nat) : Fin 5 := ⟨min 3 (v/6),by omega⟩

def rightNode (v : Nat) : Fin 5 := ⟨(leftNode v).val+1,by unfold leftNode; dsimp; omega⟩

def gap (k u a : Nat) : Fin 3 :=
  if u = a then 0 else if k*u ≤ (k-2)*a then 2 else 1

def otherCount (u a : Nat) : Fin 2 := if u = a then 0 else 1

def interpolate (v : Nat) (w : Vector Nat 5) :=
  let l := leftNode v
  let r := rightNode v
  ((knot r-v)*w.get l + (v-knot l)*w.get r) / (knot r-knot l)

def calendarScores {k : Nat} (p : Plan k) : Scores :=
  let emptyRows := Vector.ofFn fun a : Fin k =>
    Vector.ofFn fun i : Fin 2 => mixTotal p (a.val-i.val) (a.val+1) 0
  let rows := Vector.ofFn fun i : Fin 3 =>
    Vector.ofFn fun j => mixTotal p (k-1-i.val) k (knot j)
  ⟨fun u a v =>
    if v = 0 then
      if ha : a-1 < k then (emptyRows.get ⟨a-1,ha⟩).get (otherCount u a) else 0
    else interpolate v (rows.get (gap k u a))⟩

end Secretary.RankStop
