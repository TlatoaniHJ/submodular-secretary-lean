import Secretary.StopCompute

/-! Indexing and integer transition of the ordinary calendar. Row j
keeps the mass, the mean survival and k normalized rewards. -/
namespace Secretary.RankStop

section
variable {k : ℕ}

def recordGrid (x : Slot k → ℕ) : Slot k → ℕ :=
  let g := Vector.ofFn (fun j : Row k => tabulate (fun c : Column k => x (j,c)))
  fun i => g.get i.1 i.2

theorem recordGrid_eq (x : Slot k → ℕ) : recordGrid x = x := by
  ext i
  simp [recordGrid,tabulate_eq]

noncomputable def ordinaryRate (l : Row k → ℕ) (B D : ℕ) (x : Slot k → ℝ) (i : Slot k) : ℝ :=
  let j := i.1
  let z := i.2
  let stay := 2*k - l j
  let L := incoming l j
  let y := before j
  if z.val = 0 then stay * x i + L * x (y,0)
  else if z.val = 1 then
    stay * x i + (L-1 : ℕ) * x (y,1) + (if L = 0 then 0 else x (y,0) * (D-B : ℕ) / D)
  else
    let c := z.val - 1
    let g := min c L
    (stay-c : ℕ) * x i + (c-1 : ℕ) * x (j,before z) +
      ((L*c-g : ℕ) * x (y,z) + g * x (y,1)) / c

variable (l : Row k → ℕ) (B D : ℕ)

noncomputable def ordinaryMatrix : (Slot k → ℝ) →ₗ[ℝ] (Slot k → ℝ) where
  toFun := ordinaryRate l B D
  map_add' := by
    intro x y
    ext i
    simp only [ordinaryRate,Pi.add_apply]
    split_ifs <;> simp only [mul_add,add_mul,add_div] <;> abel
  map_smul' := by
    intro a x
    ext i
    simp only [ordinaryRate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem ordinary_mono : Monotone (ordinaryMatrix l B D) := by
  intro x y h i
  change ordinaryRate l B D x i ≤ ordinaryRate l B D y i
  simp only [ordinaryRate]
  split_ifs <;> gcongr <;> apply h


end
end Secretary.RankStop
