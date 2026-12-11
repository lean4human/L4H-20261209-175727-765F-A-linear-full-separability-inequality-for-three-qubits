import Target

private noncomputable def margin (σ : Matrix (QWord 3) (QWord 3) ℂ) : ℝ :=
  (1 / 5 : ℝ) * (pop σ 0 0 1 / 6 + 3 * pop σ 1 1 0 / 2) +
    (4 / 5 : ℝ) * (pop σ 0 0 0 / 12 + pop σ 0 1 1 / 12 +
      3 * pop σ 1 0 1 / 4 + 3 * pop σ 1 1 0 / 4) -
    (σ ![0, 0, 0] ![1, 1, 1]).re

private theorem margin_add (A B : Matrix (QWord 3) (QWord 3) ℂ) :
    margin (A + B) = margin A + margin B := by
  simp only [margin, pop, Matrix.add_apply, Complex.add_re]
  ring

private theorem margin_smul (t : ℝ) (A : Matrix (QWord 3) (QWord 3) ℂ) :
    margin (t • A) = t * margin A := by
  simp only [margin, pop, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
  ring

private theorem diagonal_entry (u : Fin 3 → Fin 2 → ℂ) (x y z : Fin 2) :
    pop (projOf (productVec u)) x y z =
      (‖u 0 x‖ * ‖u 1 y‖ * ‖u 2 z‖) ^ 2 := by
  change ((productVec u ![x, y, z]) * star (productVec u ![x, y, z])).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp [productVec, Fin.prod_univ_three, mul_assoc]

private theorem pure_margin (u : Fin 3 → Fin 2 → ℂ) :
    0 ≤ margin (projOf (productVec u)) := by
  let a := ‖u 0 0‖
  let A := ‖u 0 1‖
  let b := ‖u 1 0‖
  let B := ‖u 1 1‖
  let c := ‖u 2 0‖
  let C := ‖u 2 1‖
  have hcorner :
      ((projOf (productVec u)) ![0, 0, 0] ![1, 1, 1]).re ≤ a * A * (b * B * c * C) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp [projOf, Matrix.vecMulVec_apply, productVec, Fin.prod_univ_three,
      a, A, b, B, c, C]
    ring
  have hfirst : a * A * (b * B * c * C) ≤
      (a * b * C) ^ 2 / 6 + 3 * (A * B * c) ^ 2 / 2 := by
    nlinarith [sq_nonneg (a * b * C - 3 * (A * B * c))]
  have hr1 : b * B * c * C ≤ ((b * c) ^ 2 + (B * C) ^ 2) / 2 := by
    nlinarith [sq_nonneg (b * c - B * C)]
  have hr2 : b * B * c * C ≤ ((b * C) ^ 2 + (B * c) ^ 2) / 2 := by
    nlinarith [sq_nonneg (b * C - B * c)]
  have hlocal : a * A ≤ a ^ 2 / 6 + 3 * A ^ 2 / 2 := by
    nlinarith [sq_nonneg (a - 3 * A)]
  have hR : 0 ≤ b * B * c * C := by
    dsimp only [b, B, c, C]
    positivity
  have hsecond : a * A * (b * B * c * C) ≤
      (a * b * c) ^ 2 / 12 + (a * B * C) ^ 2 / 12 +
        3 * (A * b * C) ^ 2 / 4 + 3 * (A * B * c) ^ 2 / 4 := by
    calc
      _ ≤ (a ^ 2 / 6 + 3 * A ^ 2 / 2) * (b * B * c * C) :=
        mul_le_mul_of_nonneg_right hlocal hR
      _ = a ^ 2 / 6 * (b * B * c * C) + 3 * A ^ 2 / 2 * (b * B * c * C) := by ring
      _ ≤ a ^ 2 / 6 * (((b * c) ^ 2 + (B * C) ^ 2) / 2) +
          3 * A ^ 2 / 2 * (((b * C) ^ 2 + (B * c) ^ 2) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 (by positivity))
          (mul_le_mul_of_nonneg_left hr2 (by positivity))
      _ = _ := by ring
  unfold margin
  simp only [diagonal_entry]
  change 0 ≤ 1 / 5 * ((a * b * C) ^ 2 / 6 + 3 * (A * B * c) ^ 2 / 2) +
      4 / 5 * ((a * b * c) ^ 2 / 12 + (a * B * C) ^ 2 / 12 +
        3 * (A * b * C) ^ 2 / 4 + 3 * (A * B * c) ^ 2 / 4) -
      ((projOf (productVec u)) ![0, 0, 0] ![1, 1, 1]).re
  linarith only [hcorner, hfirst, hsecond]

theorem wishpool_solution : wishpool_target_prop := by
  intro σ hσ
  let halfspace : Set (Matrix (QWord 3) (QWord 3) ℂ) := {A | 0 ≤ margin A}
  have hconvex : Convex ℝ halfspace := by
    intro A hA B hB a b ha hb _
    change 0 ≤ margin A at hA
    change 0 ≤ margin B at hB
    change 0 ≤ margin (a • A + b • B)
    rw [margin_add, margin_smul, margin_smul]
    exact add_nonneg (mul_nonneg ha hA) (mul_nonneg hb hB)
  have hsubset : fullySep 3 ⊆ halfspace := by
    apply convexHull_min _ hconvex
    rintro A ⟨u, _, rfl⟩
    exact pure_margin u
  exact sub_nonneg.mp (hsubset hσ)
