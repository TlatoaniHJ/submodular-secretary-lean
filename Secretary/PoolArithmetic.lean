/-! Integer numerator recurrence for greedy draws without replacement.
At depth j the denominator for the two payoffs is the falling factorial
of the pool size times max(1,m), where m is the number of outsiders. -/
namespace Secretary.RankStop

structure PoolPay where
  ways : Nat
  core : Nat
  outside : Nat

def poolScale (m : Nat) := max 1 m

def addPay (p q : PoolPay) : PoolPay :=
  ⟨p.ways+q.ways,p.core+q.core,p.outside+q.outside⟩

def nullPay : PoolPay := ⟨0,0,0⟩

def corePay (m c b : Nat) (p : PoolPay) : PoolPay :=
  let d := (poolScale m - b) * p.ways
  if 0 < c ∧ p.core < d then
    ⟨c * p.ways, (c-1) * p.core + d, (c-1) * p.outside⟩
  else
    ⟨c * p.ways, c * p.core, c * p.outside⟩

def outsidePay (m j b : Nat) (p : PoolPay) : PoolPay :=
  if j = 0 then
    ⟨(m-b)*p.ways,0,poolScale m * p.ways⟩
  else
    ⟨(m-b)*p.ways,(m-b)*p.core,(m-b)*p.outside⟩

def poolRow (g m : Nat) : Nat → Vector PoolPay (g+1)
  | 0 => Vector.ofFn (fun x => if x.val = 0 then ⟨1,0,0⟩ else nullPay)
  | j+1 =>
    let v := poolRow g m j
    Vector.ofFn fun x =>
      let p := if x.val = 0 then nullPay else
        corePay m (g-(x.val-1)) (j-(x.val-1)) (v.get ⟨x.val-1,by omega⟩)
      addPay p (outsidePay m j (j-x.val) (v.get x))

def poolNumerator (g m j : Nat) : PoolPay :=
  (poolRow g m j).toList.foldr addPay nullPay

end Secretary.RankStop
