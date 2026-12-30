/-! Natural-number arithmetic for ordinary rank-calendar certificates.
The executable part uses only Lean's core library. -/
namespace Secretary.RankStop
section
variable {k : Nat}

def duration (Q A B : Nat) := Q * (2*(B-A)) / (B+A)

def decay (Q A B : Nat) : Nat → Nat
  | 0 => Q
  | i+1 => decay Q A B i * A / B

abbrev Row (k : Nat) := Fin (k+1)

abbrev Column (k : Nat) := Fin (k+2)

abbrev Slot (k : Nat) := Row k × Column k

def before {m : Nat} (i : Fin m) : Fin m := ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def incoming (l : Row k → Nat) (j : Row k) :=
  if j.val = 0 then 0 else l (before j)

def ordinaryStep (l : Row k → Nat) (B D : Nat) (x : Slot k → Nat) (i : Slot k) : Nat :=
  let j := i.1
  let z := i.2
  let stay := 2*k - l j
  let L := incoming l j
  let y := before j
  if z.val = 0 then stay * x i + L * x (y,0)
  else if z.val = 1 then
    stay * x i + (L-1) * x (y,1) + (if L = 0 then 0 else x (y,0) * (D-B) / D)
  else
    let c := z.val - 1
    let g := min c L
    (stay-c) * x i + (c-1) * x (j,before z) + ((L*c-g) * x (y,z) + g * x (y,1)) / c

def gridStart (S : Nat) (i : Slot k) : Nat :=
  if i.1.val = 0 ∧ i.2.val ≤ 1 then S else 0

def lastColumn (k : Nat) : Column k := ⟨k+1, Nat.lt_succ_self _⟩

abbrev Table (k : Nat) := Vector (Vector Nat (k+2)) (k+1)

def table (x : Slot k → Nat) : Table k :=
  Vector.ofFn fun j => Vector.ofFn fun c => x (j,c)

def lookup (v : Table k) (i : Slot k) : Nat := (v.get i.1).get i.2

def sumTable (l : Vector Nat (k+1)) (Q B D : Nat) (x : Table k) :
    Nat → Table k × Table k
  | 0 => (x,x)
  | j+1 =>
    let (u,v) := sumTable l Q B D x j
    let τ := duration Q B (B+1)
    let δ := Q * (j+1)
    let z := table (fun i => ordinaryStep l.get (B+1) D (lookup u) i * τ / δ)
    (z, table (fun i => lookup v i + lookup z i))

def stepTable (l : Row k → Nat) (Q B D r : Nat) (x : Table k) :=
  let v := (sumTable (Vector.ofFn l) Q B D x r).2
  let d := decay Q B (B+1) (2*k)
  table (fun i => lookup v i * d / Q)

def runTable (Q D a : Nat) (l : Nat → Row k → Nat) (r : Nat → Nat) : Nat → Table k
  | 0 => table (gridStart Q)
  | n+1 => stepTable (l (a+n)) Q (a+n) D (r (a+n)) (runTable Q D a l r n)

/- The sampling cutoff is 22%. Ranks use the rounded minimum of
1.27 k t and 0.97 (k-j) t / (1-t) at the cell midpoint. For k=25
raise the first three ranks by one before clipping to k. -/
def gridSize (k : Nat) : Nat :=
  if k ≤ 25 then 2400 else if k ≤ 26 then 1000 else if k ≤ 27 then 600 else if k ≤ 29 then 400
  else if k ≤ 34 then 250 else if k ≤ 40 then 200 else 150

def firstTick (k : Nat) : Nat := 22 * gridSize k / 100

def roundRatio (p q : Nat) := (2*p + q) / (2*q)

def ranks (k t : Nat) : Row k → Nat :=
  let v := 2*t+1
  let w := 2*gridSize k
  fun j => min k ((if k = 25 ∧ j.val ≤ 2 then 1 else 0) + min (roundRatio (127*k*v) (100*w))
    (roundRatio (97*(k-j.val)*v) (100*(w-v))))

def orderAt (k t : Nat) := 6 + 6*k/t

def precision (k : Nat) := if k ≤ 25 then 10000000000000 else if k ≤ 34 then 1000000000000 else 10000000000

def gridOutput (k : Nat) :=
  runTable (precision k) (gridSize k) (firstTick k) (ranks k) (orderAt k)
    (gridSize k - firstTick k)

def gridTotal (k : Nat) : Nat :=
  let v := gridOutput k
  ((List.finRange (k+1)).map (fun j => lookup v (j,lastColumn k))).sum

end
end Secretary.RankStop
